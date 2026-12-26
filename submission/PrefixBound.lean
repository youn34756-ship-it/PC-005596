import History
import Barriers
noncomputable section
open Set Filter Topology
namespace BLTP

def prim (x : ℝ) := x^3/24 - x^5/480 + x^7/21504 - x^9/1658880 + x^11/194641920 - x^13/32204390400
theorem dprim (x : ℝ) : HasDerivAt prim (x^2*k5 x) x := by
  unfold prim k5
  apply ((((((((hasDerivAt_id' x).fun_pow 3).div_const 24).fun_sub (((hasDerivAt_id' x).fun_pow 5).div_const 480)).fun_add (((hasDerivAt_id' x).fun_pow 7).div_const 21504)).fun_sub (((hasDerivAt_id' x).fun_pow 9).div_const 1658880)).fun_add (((hasDerivAt_id' x).fun_pow 11).div_const 194641920)).fun_sub (((hasDerivAt_id' x).fun_pow 13).div_const 32204390400)).congr_deriv
  ring

variable {P K w I : ℝ → ℝ} {d G x : ℝ}

theorem History.low (h : History K d w I G) (hx : 0 < x) (hu : x ≤ 5)
    (h5 : 5/4 ≤ w 5) : x/21 ≤ R w x := by
  have hp := rad_pos w hx
  have hw := h.nonneg hx.le
  have hz : x^2 ≤ 20*w x := by
    rcases le_total x d with ht|ht
    · linarith [h.early hx.le ht]
    rw [h.past _ (ht.trans hu)] at h5
    rw [h.past _ ht]
    nlinarith
  have a := pow_le_pow_left₀ (sq_nonneg x) hz 2
  have b := mul_le_mul_of_nonneg_right (show x^2 ≤ 41 by nlinarith) (sq_nonneg (w x))
  have c : (x*rad w x)^2 ≤ (21*w x)^2 := by
    rw [mul_pow,rsq]
    nlinarith
  unfold R
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ)<21) hp]
  nlinarith [show 0 ≤ 21*w x by positivity]

theorem History.prefix (h : History K d w I G) (k : Bessel P K)
    (h5 : 5/4 ≤ w 5) : 3/50 ≤ I 5 := by
  have hc := h.ci.mono (show Icc 0 5 ⊆ Ici (0:ℝ) from fun _ hy => hy.1)
  have he : I 0 - prim 0/21 ≤ I 5 - prim 5/21 := by
    apply rise (f:=fun y => I y - prim y/21) (by norm_num) (hc.sub (by unfold prim; fun_prop))
    intro y hy yt
    refine ⟨_,(h.di y hy).fun_sub ((dprim y).div_const 21),?_⟩
    have e := mul_le_mul_of_nonneg_left (h.low hy yt.le h5)
      (mul_nonneg hy.le (k.near hy.le yt.le))
    linarith [mul_le_mul_of_nonneg_left (k.bracket.1 y hy.le) (sq_nonneg y)]
  rw [h.i0] at he
  norm_num [prim] at he
  linarith

theorem History.positive (h : History K d w I G) (k : Bessel P K) : 0 ≤ I 5 := by
  rw [← h.i0]
  apply rise (by norm_num) (h.ci.mono (fun _ hy => hy.1))
  intro x hx hu
  exact ⟨_,h.di x hx,mul_nonneg (mul_nonneg hx.le (k.near hx.le hu.le)) (h.range hx).1⟩

end BLTP
#print axioms BLTP.History.prefix
#print axioms BLTP.History.positive

