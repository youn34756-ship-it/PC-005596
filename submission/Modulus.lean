import TailKernel
noncomputable section
open Set Filter Topology
namespace BLTP
variable {P K : ℝ → ℝ} {x : ℝ}

theorem Bessel.small (h : Bessel P K) (hx : 0 ≤ x) :
    1/2 - x^2/16 ≤ P x ∧ 1/8-x^2/96 ≤ K x ∧ K x ≤ 1/8 := by
  exact ⟨h.first.1 x hx,h.first.2.1 x hx,h.first.2.2 x hx⟩

theorem Bessel.control (h : Bessel P K) (hx : 0 ≤ x) :
    |K x| * (1+x^2) ≤ 10 ∧ |P x-4*K x| * (1+x^2) ≤ 10*x^2 := by
  obtain ⟨a,b,c⟩ := h.small hx
  obtain ⟨q,r,u⟩ := h.initial hx
  have z : |K x| ≤ 1 := by
    rcases le_total x 1 with e|e
    · exact abs_le.mpr ⟨by nlinarith,by linarith⟩
    rw [abs_mul,abs_of_nonneg hx] at u
    nlinarith [abs_nonneg (K x)]
  constructor
  · rcases le_total x 5 with ht|ht
    · rw [abs_of_nonneg (h.near hx ht)]
      nlinarith [mul_le_mul_of_nonneg_right c (sq_nonneg x)]
    have ap := apos ht
    have e := h.energy ht
    have v : V P K x ^2 / A x ≤ (9/25)^2 := by linarith [sq_nonneg (Y P x)]
    rw [div_le_iff₀ ap] at v
    have ae : A x ≤ 1 := sub_le_self _ (by positivity)
    have j : |V P K x| ≤ 1 := by nlinarith [sq_abs (V P K x)]
    unfold V at j
    obtain ⟨j1,j2⟩ := abs_le.mp j
    have m : |x^2*K x| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_mul,abs_of_nonneg (sq_nonneg x)] at m
    linarith
  rcases le_total x 1 with ht|ht
  · have j : |P x-4*K x| ≤ x^2 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_left (show x^2 ≤ 1 by nlinarith)
      (abs_nonneg (P x-4*K x))]
  obtain ⟨g,f⟩ := abs_le.mp z
  have j : |P x-4*K x| ≤ 5 := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right j (sq_nonneg x)]

theorem Bessel.modulus (h : Bessel P K) {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 ≤ C) (hC : 10 ≤ C*(1+a^2)) :
    |K b-K a| ≤ C*(b^2-a^2) := by
  have step : ∀ x, a < x → |(P x-4*K x)/x| ≤ 2*C*x := by
    intro x hx
    have xp := ha.trans_lt hx
    have z := (h.control xp.le).2
    have e : 10 ≤ C*(1+x^2) :=
      hC.trans (mul_le_mul_of_nonneg_left (by nlinarith) hc)
    rw [abs_div,abs_of_pos xp,div_le_iff₀ xp]
    apply le_of_mul_le_mul_right _ (show 0 < 1+x^2 by positivity)
    linarith [mul_le_mul_of_nonneg_right e (sq_nonneg x),sq_nonneg x]
  have ck := h.ck
  have mono : ∀ r : ℝ, |r| ≤ 1 → C*a^2+r*K a ≤ C*b^2+r*K b := by
    intro r hr
    apply rise (f:=fun y => C*y^2+r*K y) hab (by fun_prop)
    intro x hx _
    refine ⟨_,((((hasDerivAt_id' x).fun_pow 2).const_mul C).fun_add
      ((h.dk x (ha.trans_lt hx)).const_mul r)),?_⟩
    have m := mul_le_mul_of_nonneg_right hr (abs_nonneg ((P x-4*K x)/x))
    rw [← abs_mul,one_mul] at m
    have q := (abs_le.mp (m.trans (step x hx))).1
    norm_num
    linarith
  exact abs_le.mpr ⟨by linarith [mono 1 (by norm_num)], by linarith [mono (-1) (by norm_num)]⟩
end BLTP
#print axioms BLTP.Bessel.control
#print axioms BLTP.Bessel.modulus

