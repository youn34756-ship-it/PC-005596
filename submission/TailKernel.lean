import Barriers
noncomputable section
open Set Filter Topology
namespace BLTP
variable {P K : ℝ → ℝ}

def A (x : ℝ) := 1 - 1/x^2
def Y (P : ℝ → ℝ) (x : ℝ) := x*P x
def V (P K : ℝ → ℝ) (x : ℝ) := P x-x^2*K x
def B (x : ℝ) := (9/25)/x

theorem apos {x : ℝ} (hx : 5 ≤ x) : 0 < A x := by
  unfold A
  rw [sub_pos,div_lt_iff₀ (by nlinarith : 0 < x^2)]
  nlinarith

theorem db {x : ℝ} (hx : 0 < x) : HasDerivAt B (-B x/x) x := by
  apply ((hasDerivAt_const x (9/25 : ℝ)).div (hasDerivAt_id' x) hx.ne').congr_deriv
  unfold B
  field_simp
  ring

theorem Bessel.energy (h : Bessel P K) {t : ℝ} (ht : 5 ≤ t) :
    (Y P t)^2+(V P K t)^2/A t ≤ (9/25)^2 := by
  let f := fun x => -((Y P x)^2+(V P K x)^2/A x)
  have hf : f 5 ≤ f t := by
    apply rise ht
    · have cp := h.cp
      have ck := h.ck
      have ca : ContinuousOn A (Icc 5 t) :=
        continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2)
          (fun x hx => by have := hx.1; simp; linarith))
      exact ((show ContinuousOn (fun x => (Y P x)^2) (Icc 5 t) by unfold Y; fun_prop).add
        ((show ContinuousOn (fun x => (V P K x)^2) (Icc 5 t) by unfold V; fun_prop).div ca
        (fun _ hx => (apos hx.1).ne'))).neg
    intro x hx _
    have xp : 0 < x := by linarith
    have ap := apos hx.le
    have dy : HasDerivAt (Y P) (V P K x) x := by
      apply ((hasDerivAt_id' x).fun_mul (h.dp x xp)).congr_deriv
      unfold V
      ring
    have dv : HasDerivAt (V P K) (-V P K x/x-A x*Y P x) x := by
      apply ((h.dp x xp).fun_sub (((hasDerivAt_id' x).fun_pow 2).fun_mul (h.dk x xp))).congr_deriv
      unfold A Y V
      field_simp
      ring
    have da : HasDerivAt A (2/x^3) x := by
      apply (((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).fun_pow 2)
        (by dsimp; positivity)).const_sub 1).congr_deriv
      field_simp
      ring
    refine ⟨2*(V P K x)^2/(x*A x)+2*(V P K x)^2/(x^3*(A x)^2),?_,by positivity⟩
    apply (((dy.fun_pow 2).add ((dv.fun_pow 2).div da ap.ne')).neg).congr_deriv
    dsimp
    field_simp
    ring
  obtain ⟨a,b,c,d⟩ := h.at_five
  have e1 : (Y P 5)^2 ≤ (33/100)^2 := by unfold Y; nlinarith
  have e2 : (V P K 5)^2 ≤ (116/1000)^2 := by
    have e : -116/1000 ≤ V P K 5 := by unfold V; linarith
    have g : V P K 5 ≤ 0 := by unfold V; linarith
    nlinarith
  have a5 : A 5 = 24/25 := by norm_num [A]
  unfold f at hf
  rw [a5] at hf
  linarith

theorem Bessel.tail (h : Bessel P K) {t : ℝ} (ht : 5 ≤ t) :
    -B t ≤ P t ∧ P t ≤ B t := by
  have tp : 0 < t := by linarith
  have ap := apos ht
  have he : (t*P t)^2 ≤ (9/25)^2 := le_trans
    (le_add_of_nonneg_right (show 0 ≤ (V P K t)^2/A t by positivity)) (h.energy ht)
  unfold B
  rw [neg_div',div_le_iff₀ tp,le_div_iff₀ tp]
  constructor <;> nlinarith
end BLTP
#print axioms BLTP.Bessel.energy
#print axioms BLTP.Bessel.tail

