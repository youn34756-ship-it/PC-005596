import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
noncomputable section
open Set Filter Topology
namespace BLTP

/-- Monotonicity certificate on a closed interval. -/
theorem rise {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x, a < x → x < b → ∃ v, HasDerivAt f v x ∧ 0 ≤ v) : f a ≤ f b := by
  have h : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    · rw [interior_Icc]
      intro x hx
      obtain ⟨v,hv,_⟩ := hd x hx.1 hx.2
      exact hv.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨v,hv,hp⟩ := hd x hx.1 hx.2
      rwa [hv.deriv]
  exact h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- Normalization of P = J₁(x)/x, K = J₂(x)/x² by their regular
first-order system. Only positive arguments enter the derivatives. -/
structure Bessel (P K : ℝ → ℝ) : Prop where
  cp : Continuous P
  ck : Continuous K
  p0 : P 0 = 1/2
  k0 : K 0 = 1/8
  dp : ∀ x : ℝ, 0 < x → HasDerivAt P (-x*K x) x
  dk : ∀ x : ℝ, 0 < x → HasDerivAt K ((P x-4*K x)/x) x

variable {P K : ℝ → ℝ}

theorem Bessel.initial (h : Bessel P K) {t : ℝ} (ht : 0 ≤ t) :
    P t ≤ 1/2 ∧ -1/2 ≤ P t ∧ |t*K t| ≤ 1/2 := by
  let f := fun x => -((P x)^2 + (x*K x)^2)
  have cp := h.cp
  have ck := h.ck
  have hf : f 0 ≤ f t := by
    apply rise ht (by unfold f; fun_prop)
    intro x hx _
    refine ⟨6*x*(K x)^2,?_,by positivity⟩
    have h1 := (((h.dp x hx).pow 2).add (((hasDerivAt_id' x).fun_mul (h.dk x hx)).pow 2)).neg
    apply h1.congr_deriv
    field_simp
    ring
  simp only [f,h.p0] at hf
  have he : |t*K t|^2 = (t*K t)^2 := sq_abs _
  exact ⟨by nlinarith [sq_nonneg (t*K t)],by nlinarith [sq_nonneg (t*K t)],
    by nlinarith [sq_nonneg (P t)]⟩

/-- Differentiated Bessel recurrence, removing the singularity at zero. -/
theorem Bessel.weighted (h : Bessel P K) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => y^4*K y) (x^3*P x) x := by
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul (h.dk x hx)).congr_deriv
  field_simp
  ring

def Bounds (f g : ℝ → ℝ) : Prop := ∀ x, 0 ≤ x → f x ≤ g x

theorem compare {f g df dg : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ x, 0 < x → HasDerivAt f (df x) x)
    (hg : ∀ x, 0 < x → HasDerivAt g (dg x) x)
    (h0 : f 0 ≤ g 0) (hd : Bounds df dg) : Bounds f g := by
  intro t ht
  have he : g 0-f 0 ≤ g t-f t := by
    apply rise (f:=fun x => g x-f x) ht (by fun_prop)
    intro x hx _
    exact ⟨_,(hg x hx).fun_sub (hf x hx),sub_nonneg.mpr (hd x hx.le)⟩
  linarith

theorem compareK {p k q l : ℝ → ℝ}
    (ck : Continuous k) (cl : Continuous l)
    (hk : ∀ x, 0 < x → HasDerivAt (fun y => y^4*k y) (x^3*p x) x)
    (hl : ∀ x, 0 < x → HasDerivAt (fun y => y^4*l y) (x^3*q x) x)
    (h0 : k 0 ≤ l 0) (hd : Bounds p q) : Bounds k l := by
  intro t ht
  rcases ht.eq_or_lt with he|he
  · exact he ▸ h0
  apply le_of_mul_le_mul_left _ (pow_pos he 4)
  exact compare (df:=fun x => x^3*p x) (dg:=fun x => x^3*q x)
    (by fun_prop) (by fun_prop) hk hl (by norm_num)
    (fun x hx => mul_le_mul_of_nonneg_left (hd x hx) (by positivity)) t ht

theorem compareP {p k q l : ℝ → ℝ}
    (cp : Continuous p) (cq : Continuous q)
    (hp : ∀ x, 0 < x → HasDerivAt p (-x*k x) x)
    (hq : ∀ x, 0 < x → HasDerivAt q (-x*l x) x)
    (h0 : p 0 ≤ q 0) (hd : Bounds l k) : Bounds p q :=
  compare (df:=fun x => -x*k x) (dg:=fun x => -x*l x) cp cq hp hq h0
    (fun x hx => mul_le_mul_of_nonpos_left (hd x hx) (neg_nonpos.mpr hx))

end BLTP
#print axioms BLTP.Bessel.initial
#print axioms BLTP.Bessel.weighted
#print axioms BLTP.compareK
#print axioms BLTP.compareP
