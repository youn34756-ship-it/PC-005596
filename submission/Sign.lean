import Change
import Force
noncomputable section
open Set Filter Topology
namespace BLTP

def accel (η z : ℝ) := 2*η*(1/10+z)

structure Solution (K : ℝ → ℝ) (η : ℝ) (x p G : ℝ → ℝ) : Prop extends Path x p where
  cg : ContinuousOn G (Ici 0)
  eqn : ∀ t, 0 < t → HasDerivAt p (accel η (G t)) t
  integral : ∀ t, 0 ≤ t → IntegralForce K x p t (G t)

variable {P K x p G : ℝ → ℝ} {η t : ℝ}

theorem Solution.boost (h : Solution K η x p G) (k : Bessel P K) (he : 1 ≤ η)
    (ht : 0 ≤ t) : 1/10 < accel η (G t) := by
  let a := fun y => accel η (G y)
  by_contra! hm
  have ca : ContinuousOn a (Ici 0) := by
    have := h.cg
    unfold a accel
    fun_prop
  have cs : IsClosed (Ici 0 ∩ a ⁻¹' Iic (1/10)) :=
    ca.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  obtain ⟨b,⟨hb,hb0,hb1⟩,least⟩ := (isCompact_Icc.inter_right
    (s:=Icc (0:ℝ) t) cs).exists_isLeast ⟨t,⟨ht,le_rfl⟩,ht,hm⟩
  have prior : ∀ s, 0 < s → s < b → ∃ u, 1/10 ≤ u ∧ HasDerivAt p u s := by
    intro s hs hy
    refine ⟨_,?_,h.eqn s hs⟩
    by_contra! no
    exact hy.not_ge (least (show s ∈ Icc (0:ℝ) t ∩ (Ici 0 ∩ a ⁻¹' Iic (1/10)) from
      ⟨⟨hs.le,hy.le.trans hb.2⟩,hs.le,no.le⟩))
  obtain ⟨d,w,I,history⟩ := h.toPath.change hb0 prior (h.integral b hb0)
  have lo := history.force k
  change 2*η*(1/10+G b) ≤ 1/10 at hb1
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 1/10+G b by linarith)]

theorem Solution.growth (h : Solution K η x p G) (k : Bessel P K) (he : 1 ≤ η)
    (ht : 0 ≤ t) : t/10 ≤ p t := by
  have cp := h.cp
  have q : p 0 - 0/10 ≤ p t - t/10 := by
    apply rise (f:=fun y => p y - y/10) ht (by fun_prop)
    intro y hy _
    exact ⟨_,(h.eqn y hy).fun_sub ((hasDerivAt_id' y).div_const 10),
      sub_nonneg.mpr (h.boost k he hy.le).le⟩
  rw [(h.rest _ le_rfl).2] at q
  linarith

theorem Solution.sign (h : Solution K η x p G) (k : Bessel P K) (he : 1 ≤ η)
    {c : ℝ} (hc : 0 < c) (ht : 0 < t) : -c*speed (p t) < 0 := by
  have pt : 0 < p t := lt_of_lt_of_le (by positivity) (h.growth k he ht.le)
  exact mul_neg_of_neg_of_pos (by linarith) (div_pos pt (gpos _))

end BLTP
#print axioms BLTP.Solution.boost
#print axioms BLTP.Solution.growth
#print axioms BLTP.Solution.sign

