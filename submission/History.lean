import Kernel
noncomputable section
open Set Filter Topology
namespace BLTP

def rad (w : ℝ → ℝ) (x : ℝ) := Real.sqrt (x^2+(w x)^2)
def R (w : ℝ → ℝ) (x : ℝ) := w x / rad w x

structure History (K : ℝ → ℝ) (d : ℝ) (w I : ℝ → ℝ) (G : ℝ) : Prop where
  hd : 0 ≤ d
  cw : ContinuousOn w (Ici 0)
  ci : ContinuousOn I (Ici 0)
  w0 : w 0 = 0
  i0 : I 0 = 0
  dw : ∀ x, 0 < x → x < d → ∃ a, 1/10 ≤ a ∧ HasDerivAt w (x*a) x
  past : ∀ x, d ≤ x → w x = w d
  di : ∀ x, 0 < x → HasDerivAt I (x*K x*R w x) x
  lim : Tendsto I atTop (𝓝 G)

variable {K w I : ℝ → ℝ} {d G x : ℝ}

theorem rad_pos (w : ℝ → ℝ) (hx : 0 < x) : 0 < rad w x := by
  unfold rad
  positivity

theorem rsq (w : ℝ → ℝ) (x : ℝ) : (rad w x)^2 = x^2+(w x)^2 :=
  Real.sq_sqrt (by positivity)

theorem History.early (h : History K d w I G) (hx : 0 ≤ x) (ht : x ≤ d) :
    x^2/20 ≤ w x := by
  have hc := h.cw.mono (show Icc 0 x ⊆ Ici 0 from fun _ hy => hy.1)
  have he : w 0 - 0^2/20 ≤ w x - x^2/20 := by
    apply rise (f:=fun y => w y - y^2/20) hx (hc.sub (by fun_prop))
    intro y hy yt
    obtain ⟨a,ha,hda⟩ := h.dw y hy (yt.trans_le ht)
    refine ⟨_,hda.fun_sub (((hasDerivAt_id' y).fun_pow 2).div_const 20),?_⟩
    norm_num
    nlinarith
  rw [h.w0] at he
  linarith

theorem History.nonneg (h : History K d w I G) (hx : 0 ≤ x) : 0 ≤ w x := by
  rcases le_total x d with h1|h1
  · exact le_trans (by positivity) (h.early hx h1)
  · rw [h.past _ h1]
    exact le_trans (by positivity) (h.early h.hd le_rfl)

theorem History.range (h : History K d w I G) (hx : 0 < x) :
    0 ≤ R w x ∧ R w x ≤ 1 := by
  have hp := rad_pos w hx
  have hw := h.nonneg hx.le
  unfold R
  rw [div_le_iff₀ hp]
  exact ⟨by positivity,by nlinarith [rsq w x]⟩

theorem History.static (h : History K d w I G) (hx : d < x) : HasDerivAt w 0 x := by
  apply (hasDerivAt_const x (w d)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact h.past y (le_of_lt hy)

theorem History.rate (h : History K d w I G) (hx : 0 < x) (he : x ≠ d) :
    ∃ b, HasDerivAt w b x ∧ 0 ≤ b := by
  rcases lt_or_gt_of_ne he with ht|ht
  · obtain ⟨a,ha,hd⟩ := h.dw x hx ht
    exact ⟨_,hd,mul_nonneg hx.le (by linarith)⟩
  exact ⟨_,h.static ht,le_rfl⟩

theorem dr {b : ℝ} (hx : 0 < x) (hw : HasDerivAt w b x) :
    HasDerivAt (R w) ((x^2*b-x*w x)/(rad w x)^3) x := by
  have hr : HasDerivAt (rad w) ((x+w x*b)/rad w x) x := by
    apply ((((hasDerivAt_id' x).fun_pow 2).fun_add (hw.fun_pow 2)).sqrt
      (by dsimp; positivity)).congr_deriv
    unfold rad
    ring
  have hn := rad_pos w hx
  apply (hw.div hr hn.ne').congr_deriv
  field_simp
  linear_combination b * rsq w x

theorem History.dratio (h : History K d w I G) (hx : 0 < x) (he : x ≠ d) :
    ∃ u, HasDerivAt (R w) u x ∧ -(R w x*(1-(R w x)^2))/x ≤ u := by
  obtain ⟨b,hb,h0⟩ := h.rate hx he
  refine ⟨_,dr hx hb,?_⟩
  have hn := rad_pos w hx
  have e : -(R w x*(1-(R w x)^2))/x = -x*w x/(rad w x)^3 := by
    unfold R
    field_simp
    linear_combination -w x * rsq w x
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ x^2*b by positivity]) (by positivity)

end BLTP
#print axioms BLTP.History.early
#print axioms BLTP.History.dratio

