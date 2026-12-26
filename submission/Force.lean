import PrefixBound
import TailBound
noncomputable section
open Set Filter Topology
namespace BLTP

variable {P K w I : ℝ → ℝ} {d G : ℝ}

theorem History.short (h : History K d w I G) (k : Bessel P K)
    (hs : w 5 < 5/4) : -9/250 ≤ G := by
  have hd : d < 5 := by
    by_contra! ht
    linarith [h.early (by norm_num : (0:ℝ) ≤ 5) ht]
  have e : I 5 + (P 5+(-1)*B 5)*R w 5 - 0*B 5 ≤ G := by
    apply h.bound k (by norm_num) le_rfl
    intro x hx _
    have xp : 0 < x := by linarith
    have bp : 0 ≤ B x := by unfold B; positivity
    have wn := h.nonneg xp.le
    have rp := rad_pos w xp
    refine ⟨_,dr xp (h.static (hd.trans hx)),?_⟩
    apply add_nonneg
    · apply mul_nonneg_of_nonpos_of_nonpos
      · linarith [(k.tail hx.le).2]
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith [mul_nonneg xp.le wn]) (by positivity)
    exact mul_nonneg (by linarith [(h.range xp).1]) (by positivity)
  have rp := rad_pos w (by norm_num : (0:ℝ) < 5)
  have rh : R w 5 ≤ 1/4 := by
    unfold R
    rw [div_le_iff₀ rp]
    nlinarith [rsq w 5, sq_nonneg (w 5)]
  have q := mul_le_mul_of_nonneg_right (k.tail (le_refl 5)).1
    (h.range (by norm_num : (0:ℝ)<5)).1
  unfold B at e q
  linarith [h.positive k]

theorem History.force (h : History K d w I G) (k : Bessel P K) : -6/125 ≤ G := by
  rcases lt_or_ge (w 5) (5/4) with hs|hl
  · linarith [h.short k hs]
  linarith [h.long k, h.prefix k hl]

end BLTP
#print axioms BLTP.History.short
#print axioms BLTP.History.force

