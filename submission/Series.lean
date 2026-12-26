import Kernel
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
noncomputable section
open Set Filter Topology
namespace BLTP

/-- J_ν(x) / x^ν, regularized by its defining series. -/
def term (ν n : ℕ) (x : ℝ) :=
  (-1:ℝ)^n*x^(2*n)/(2^(ν+2*n)*(n.factorial : ℝ)*((n+ν).factorial : ℝ))
def S (ν : ℕ) (x : ℝ) := ∑' n, term ν n x

theorem term_est (ν n : ℕ) {x R : ℝ} (hx : |x| ≤ R) :
    ‖term ν n x‖ ≤ (R^2)^n / (n.factorial : ℝ) := by
  rw [Real.norm_eq_abs,term,abs_div,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (by positivity : 0 < (2:ℝ)^(ν+2*n)*n.factorial*(n+ν).factorial),← pow_mul]
  have a : 1 ≤ ((n+ν).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n+ν)
  have b : 1 ≤ (2:ℝ)^(ν+2*n) := one_le_pow₀ (by norm_num)
  have r := (abs_nonneg x).trans hx
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx (2*n))
    (by positivity : 0 ≤ (2:ℝ)^(ν+2*n)*n.factorial*(n+ν).factorial)).trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact le_trans (le_mul_of_one_le_left (by positivity) b)
    (le_mul_of_one_le_right (by positivity) a)

theorem term_sum (ν : ℕ) (x : ℝ) : Summable (fun n => term ν n x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (|x|^2)) (fun n => term_est ν n le_rfl)

theorem splitS (ν : ℕ) (x : ℝ) :
    S ν x = 1/(2^ν*(ν.factorial : ℝ)) + ∑' n, term ν (n+1) x := by
  unfold S
  rw [(term_sum ν x).tsum_eq_zero_add]
  simp [term]

theorem S_zero (ν : ℕ) : S ν 0 = 1/(2^ν*(ν.factorial : ℝ)) := by
  rw [splitS]
  simp [term]

theorem dterm (ν n : ℕ) (x : ℝ) :
    HasDerivAt (term ν (n+1)) (-x*term (ν+1) n x) x := by
  unfold term
  apply ((((hasDerivAt_id' x).fun_pow (2*(n+1))).const_mul ((-1:ℝ)^(n+1))).div_const
    (2^(ν+2*(n+1))*((n+1).factorial : ℝ)*((n+1+ν).factorial : ℝ))).congr_deriv
  rw [show 2*(n+1)-1 = 2*n+1 by omega,show n+1+ν = n+(ν+1) by omega,
      Nat.factorial_succ n,show ν+2*(n+1) = ν+1+2*n+1 by omega]
  push_cast
  rw [pow_succ x,pow_succ (-1:ℝ),pow_succ (2:ℝ) (ν+1+2*n)]
  field_simp

theorem dS (ν : ℕ) (x : ℝ) : HasDerivAt (S ν) (-x*S (ν+1) x) x := by
  let R := |x|+1
  have rp : 0 < R := by unfold R; positivity
  have mx : x ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  have u := (Real.summable_pow_div_factorial (R^2)).mul_left R
  have dm : HasDerivAt (fun y => ∑' n, term ν (n+1) y)
      (∑' n, -x*term (ν+1) n x) x := by
    apply hasDerivAt_tsum_of_isPreconnected
      (g:=fun n => term ν (n+1)) (g':=fun n y => -y*term (ν+1) n y)
      u isOpen_Ioo isPreconnected_Ioo (fun n y _ => dterm ν n y) _
      mx ((summable_nat_add_iff 1).mpr (term_sum ν x)) mx
    intro n y hy
    have hy' := (abs_lt.mpr hy).le
    rw [norm_mul,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul hy' (term_est _ _ hy') (norm_nonneg _) rp.le
  rw [tsum_mul_left] at dm
  have eq : S ν = fun y => 1/(2^ν*(ν.factorial : ℝ)) + ∑' n, term ν (n+1) y :=
    funext (splitS ν)
  rw [eq]
  exact dm.const_add _

theorem relation (n : ℕ) (x : ℝ) :
    term 1 (n+1) x - 4*term 2 (n+1) x = -x^2*term 3 n x := by
  unfold term
  rw [show n+1+2 = n+3 by omega,show n+1+1 = n+2 by omega,
    show 1+2*(n+1) = 3+2*n by omega,show 2+2*(n+1) = 3+2*n+1 by omega,
    pow_succ (2:ℝ) (3+2*n),show 2*(n+1) = 2*n+2 by omega,pow_add x,
    Nat.factorial_succ (n+2),Nat.factorial_succ (n+1),Nat.factorial_succ n,pow_succ (-1:ℝ)]
  push_cast
  field_simp
  ring

theorem regular : Bessel (S 1) (S 2) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun x => (dS 1 x).continuousAt),
    continuous_iff_continuousAt.mpr (fun x => (dS 2 x).continuousAt),
    by norm_num [S_zero,Nat.factorial],by norm_num [S_zero,Nat.factorial],fun y _ => dS 1 y,?_⟩
  intro x hx
  apply (dS 2 x).congr_deriv
  have a := (summable_nat_add_iff 1).mpr (term_sum 1 x)
  have b := (summable_nat_add_iff 1).mpr (term_sum 2 x)
  have r : (∑' n, term 1 (n+1) x) - 4*(∑' n, term 2 (n+1) x) = -x^2*S 3 x := by
    rw [← tsum_mul_left,← a.tsum_sub (b.mul_left 4),S,← tsum_mul_left]
    exact tsum_congr (fun n => relation n x)
  rw [eq_div_iff hx.ne',splitS 1,splitS 2]
  norm_num [Nat.factorial] at *
  linarith
end BLTP
#print axioms BLTP.dS
#print axioms BLTP.regular

