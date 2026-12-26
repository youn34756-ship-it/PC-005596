import History
import TailKernel
noncomputable section
open Set Filter Topology
namespace BLTP

theorem corner {f : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x, a < x → x < b → x ≠ d → ∃ v, HasDerivAt f v x ∧ 0 ≤ v) :
    f a ≤ f b := by
  by_cases e : a < d ∧ d < b
  · apply le_trans (b:=f d)
    · apply rise e.1.le (hc.mono (Icc_subset_Icc_right e.2.le))
      exact fun x hx hy => hd x hx (hy.trans e.2) hy.ne
    apply rise e.2.le (hc.mono (Icc_subset_Icc_left e.1.le))
    exact fun x hx hy => hd x (e.1.trans hx) hy hx.ne'
  apply rise hab hc
  intro x hx hy
  exact hd x hx hy (by rintro rfl; exact e ⟨hx,hy⟩)

variable {P K w I : ℝ → ℝ} {d G : ℝ}

theorem History.bound (h : History K d w I G) (k : Bessel P K)
    {c m : ℝ} (hc : c ≤ 1) (hm : 0 ≤ m)
    (step : ∀ x, 5 < x → x ≠ d → ∃ u, HasDerivAt (R w) u x ∧
       0 ≤ (P x + c*B x)*u + (m-c*R w x)*(B x/x)) :
    I 5 + (P 5+c*B 5)*R w 5 - m*B 5 ≤ G := by
  let f := fun y => I y + (P y+c*B y)*R w y - m*B y
  have bl : Tendsto B atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have li : Tendsto (fun y => I y + 2*B y) atTop (𝓝 G) := by
    simpa using h.lim.add (bl.const_mul 2)
  apply ge_of_tendsto li
  filter_upwards [eventually_ge_atTop (5:ℝ)] with t ht
  have hf : f 5 ≤ f t := by
    apply corner (d:=d) ht
    · have sub : Icc 5 t ⊆ Ici (0:ℝ) := fun _ hy => le_trans (by norm_num) hy.1
      have cp := k.cp
      have cw := h.cw.mono sub
      have ci := h.ci.mono sub
      have cb : ContinuousOn B (Icc 5 t) :=
        continuousOn_const.div continuousOn_id (fun x hx => by have := hx.1; dsimp; linarith)
      have cr : ContinuousOn (R w) (Icc 5 t) := cw.div
        (((continuousOn_id.pow 2).add (cw.pow 2)).sqrt)
        (fun x hx => (rad_pos w (by have := hx.1; linarith : 0 < x)).ne')
      unfold f
      exact (ci.add ((cp.continuousOn.add (continuousOn_const.mul cb)).mul cr)).sub
        (continuousOn_const.mul cb)
    intro x hx _ ne
    have xp : 0 < x := by linarith
    obtain ⟨u,du,hu⟩ := step x hx ne
    refine ⟨_,?_,hu⟩
    apply (((h.di x xp).fun_add (((k.dp x xp).fun_add ((db xp).const_mul c)).fun_mul du)).fun_sub
      ((db xp).const_mul m)).congr_deriv
    ring
  apply hf.trans
  have tp : 0 < t := by linarith
  have bp : 0 ≤ B t := by unfold B; positivity
  obtain ⟨rn,ru⟩ := h.range tp
  have cp : P t+c*B t ≤ 2*B t := by
    linarith [(k.tail ht).2,mul_le_mul_of_nonneg_right hc bp]
  unfold f
  linarith [mul_le_mul_of_nonneg_right cp rn,mul_le_mul_of_nonneg_left ru bp,mul_nonneg hm bp]

theorem cubic {r : ℝ} (hn : 0 ≤ r) (hu : r ≤ 1) : 3*r-2*r^3 ≤ 3/2 := by
  linarith [mul_nonneg (sq_nonneg (r-7/10)) (show 0 ≤ 2*r+28/10 by positivity)]

theorem History.long (h : History K d w I G) (k : Bessel P K) :
    I 5 - 27/250 ≤ G := by
  have e : I 5+(P 5+1*B 5)*R w 5-3/2*B 5 ≤ G := by
    apply h.bound k le_rfl (by norm_num)
    intro x hx ne
    have xp : 0 < x := by linarith
    have bp : 0 ≤ B x := by unfold B; positivity
    obtain ⟨a,b⟩ := k.tail hx.le
    obtain ⟨rn,ru⟩ := h.range xp
    obtain ⟨u,du,hu⟩ := h.dratio xp ne
    refine ⟨u,du,?_⟩
    have p : 0 ≤ P x+B x := by linarith
    have r : 0 ≤ R w x*(1-(R w x)^2) := mul_nonneg rn (by nlinarith)
    have q := mul_le_mul_of_nonneg_left hu p
    have g := mul_le_mul_of_nonneg_right (show P x+B x ≤ 2*B x by linarith)
      (div_nonneg r xp.le)
    have j := mul_le_mul_of_nonneg_right (cubic rn ru) (div_nonneg bp xp.le)
    simp only [div_eq_mul_inv] at q g j ⊢
    linarith
  have a := mul_nonneg (show 0 ≤ P 5+B 5 by linarith [(k.tail (le_refl 5)).1])
    (h.range (by norm_num : (0:ℝ)<5)).1
  unfold B at e a
  linarith

end BLTP
#print axioms BLTP.History.bound
#print axioms BLTP.History.long

