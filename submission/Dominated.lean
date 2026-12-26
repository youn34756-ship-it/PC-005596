import Speed
import Modulus
noncomputable section
open Set Filter Topology
namespace BLTP

def rho (T : ℝ) := (1+T^2)⁻¹
def amp (t : ℝ) := 10*(1+t^2)*(2*t+4*t^3)
def scale (t T : ℝ) := 10*(1+t^2)*rho T

variable {P K x p y q : ℝ → ℝ} {t T δ : ℝ}

theorem Path.dom (h : Path x p) (ht : 0 ≤ t) (hT : 0 < T) :
    10 ≤ scale t T * (1+(dist x t T)^2) := by
  have a : gap x t T ^2 ≤ t^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.gap_bound ht hT) 2
  have u : T^2 = dist x t T ^2 + gap x t T ^2 := by
    rw [dist,Real.sq_sqrt (h.timelike t hT).le]
    ring
  unfold scale rho
  field_simp
  nlinarith [sq_nonneg (t*dist x t T)]

theorem Path.major (h : Path x p) (k : Bessel P K) (ht : 0 ≤ t) (hT : 0 < T) :
    |F K x p t T| ≤ amp t*rho T := by
  have c : |K (dist x t T)| ≤ scale t T := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+(dist x t T)^2 by positivity)
    exact (k.control (Real.sqrt_nonneg _)).1.trans (h.dom ht hT)
  change |K _ * jump x p t T| ≤ _
  rw [abs_mul]
  have sn : 0 ≤ scale t T := by unfold scale rho; positivity
  apply (mul_le_mul c (h.jump_bound ht hT) (abs_nonneg _) sn).trans
  unfold scale amp rho
  linarith [show 0 ≤ (10*(1+t^2))*(4*t^3)*(1+T^2)⁻¹ by positivity]

theorem Path.diffK (h : Path x p) (g : Path y q) (k : Bessel P K)
    (ht : 0 ≤ t) (hT : 0 < T) (hd : 0 ≤ δ) (e : ∀ s, s ≤ t → |p s-q s| ≤ δ) :
    |K (dist x t T)-K (dist y t T)| ≤ scale t T * (2*t^2*δ) := by
  have sn : 0 ≤ scale t T := by unfold scale rho; positivity
  have r : |(dist x t T)^2-(dist y t T)^2| ≤ 2*t^2*δ := by
    have f := mul_le_mul (h.difference g ht hT hd e).1
      ((abs_add_le (gap x t T) (gap y t T)).trans
        (add_le_add (h.gap_bound ht hT) (g.gap_bound ht hT))) (abs_nonneg _) (mul_nonneg ht hd)
    rw [← abs_mul,mul_comm (gap x t T-gap y t T),← sq_sub_sq] at f
    rw [dist,dist,Real.sq_sqrt (h.timelike t hT).le,Real.sq_sqrt (g.timelike t hT).le,
      show T^2-gap x t T^2-(T^2-gap y t T^2) = -(gap x t T^2-gap y t T^2) by ring,abs_neg]
    linarith
  rcases le_total (dist x t T) (dist y t T) with a|a
  · rw [abs_sub_comm]
    exact (k.modulus (a:=dist x t T) (Real.sqrt_nonneg _) a sn (h.dom ht hT)).trans
      (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp r).1]) sn)
  exact (k.modulus (a:=dist y t T) (Real.sqrt_nonneg _) a sn (g.dom ht hT)).trans
    (mul_le_mul_of_nonneg_left (abs_le.mp r).2 sn)

theorem Path.diffF (h : Path x p) (g : Path y q) (k : Bessel P K)
    (ht : 0 ≤ t) (hT : 0 < T) (hd : 0 ≤ δ) (e : ∀ s, s ≤ t → |p s-q s| ≤ δ) :
    |F K x p t T-F K y q t T| ≤ amp t*δ*rho T := by
  have sn : 0 ≤ scale t T := by unfold scale rho; positivity
  have c : |K (dist x t T)| ≤ scale t T := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+(dist x t T)^2 by positivity)
    exact (k.control (Real.sqrt_nonneg _)).1.trans (h.dom ht hT)
  have r := mul_le_mul c (h.difference g ht hT hd e).2 (abs_nonneg _) sn
  have j := mul_le_mul (h.diffK g k ht hT hd e) (g.jump_bound ht hT)
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at r j
  have eq : F K x p t T-F K y q t T =
      K (dist x t T)*(jump x p t T-jump y q t T) +
      (K (dist x t T)-K (dist y t T))*jump y q t T := by unfold F jump; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  apply (add_le_add r j).trans
  unfold scale amp
  exact le_of_eq (by ring)

end BLTP
#print axioms BLTP.Path.major
#print axioms BLTP.Path.diffF

