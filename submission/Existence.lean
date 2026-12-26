import Weight
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
noncomputable section
open MeasureTheory Set Filter Topology
namespace BLTP
abbrev Space := BoundedContinuousFunction ℝ ℝ

def decode (η : ℝ) (z : Space) (t : ℝ) := weight η t * (z (max t 0)-z 0)
def update (K : ℝ → ℝ) (η : ℝ) (z : Space) (t : ℝ) :=
  advance K η (decode η z) t / weight η t

theorem decoded (η : ℝ) (z : Space) : Input (decode η z) := by
  constructor
  · exact (cwgt η).mul ((z.continuous.comp (continuous_id.max continuous_const)).sub continuous_const)
  intro t ht
  simp [decode,max_eq_right ht]

variable {P K : ℝ → ℝ} {η t : ℝ}

theorem update_bd (k : Bessel P K) (he : 1 ≤ η) (z : Space) (t : ℝ) :
    |update K η z t| ≤ 1 := by
  unfold update
  rw [abs_div,abs_of_pos (wp η t),div_le_iff₀ (wp η t),one_mul]
  rcases le_total t 0 with ht|ht
  · rw [((decoded η z).step k η).past _ ht,abs_zero]
    exact (wp _ _).le
  exact (decoded η z).weighted k he ht

def operator (k : Bessel P K) (he : 1 ≤ η) (z : Space) : Space :=
  BoundedContinuousFunction.mkOfBound
    ⟨update K η z, ((decoded η z).step k η).cp.div (cwgt η) (fun y => (wp η y).ne')⟩
    2 (by
      intro x y
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (update_bd k he z x) (update_bd k he z y)
        |>.trans (by norm_num)))

theorem decode_lip (he : 1 ≤ η) (z u : Space) (_ht : 0 ≤ t) :
    ∀ s, s ≤ t → |decode η z s-decode η u s| ≤
      weight η t * (2*Dist.dist z u) := by
  intro s hs
  have d : ∀ r, |z r-u r| ≤ Dist.dist z u := by
    intro r
    rw [← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist r
  rcases le_total s 0 with a|a
  · rw [(decoded η z).past _ a,(decoded η u).past _ a,sub_self,abs_zero]
    exact mul_nonneg (wp _ _).le (by positivity)
  unfold decode
  rw [← mul_sub,abs_mul,abs_of_pos (wp η s),sub_sub_sub_comm]
  apply mul_le_mul (weight_mono he a hs) _ (abs_nonneg _) (wp _ _).le
  exact (abs_sub _ _).trans (by linarith [d (max s 0),d 0])

theorem update_lip (k : Bessel P K) (he : 1 ≤ η) (z u : Space) (t : ℝ) :
    |update K η z t-update K η u t| ≤ (1/2)*Dist.dist z u := by
  let r : ℝ := (1/2)*Dist.dist z u
  have rn : 0 ≤ r := by unfold r; positivity
  have h := decoded η z
  have g := decoded η u
  have a := h.step k η
  have b := g.step k η
  unfold update
  rw [← sub_div,abs_div,abs_of_pos (wp η t),div_le_iff₀ (wp η t)]
  rcases le_total t 0 with ht|ht
  · rw [a.past _ ht,b.past _ ht,sub_self,abs_zero]
    exact mul_nonneg rn (wp _ _).le
  apply cmp (g:=fun t => r*weight η t) (a.cp.sub b.cp) (continuous_const.mul (cwgt η))
    (by simp [a.past _ le_rfl,b.past _ le_rfl]) (mul_nonneg rn (wp _ _).le) ht
  intro y hy _
  refine ⟨_,_,(h.dstep k η hy).fun_sub (g.dstep k η hy),(dwgt η y).const_mul r,?_⟩
  have yw := wp η y
  have ep : 0 < η := by linarith
  have dl := h.path.lip g.path k hy.le (mul_nonneg yw.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (show 0 ≤ Dist.dist z u from dist_nonneg))) (decode_lip he z u hy.le)
  unfold accel
  rw [← mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*η)]
  apply (mul_le_mul_of_nonneg_left dl (by positivity : 0 ≤ 2*η)).trans
  unfold r coeff
  linarith [show 0 ≤ η*weight η y*Dist.dist z u by positivity]

theorem contract (k : Bessel P K) (he : 1 ≤ η) :
    ContractingWith ⟨1/2,by norm_num⟩ (operator k he) := by
  refine ⟨by change (1:ℝ)/2 < 1; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro z u
  apply (BoundedContinuousFunction.dist_le (show (0:ℝ) ≤ 1/2 * Dist.dist z u from mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro t
  rw [Real.dist_eq]
  exact update_lip k he z u t

theorem existence (k : Bessel P K) (he : 1 ≤ η) : ∃ x p G, Solution K η x p G := by
  let z := ContractingWith.fixedPoint _ (contract k he)
  have eq : ∀ t, update K η z t = z t := fun t =>
    congrArg (fun f : Space => f t) (contract k he).fixedPoint_isFixedPt
  have h := decoded η z
  have a := h.step k η
  have z0 : z 0 = 0 := by
    have e := eq 0
    rw [update,a.past _ le_rfl,zero_div] at e
    exact e.symm
  have fix : advance K η (decode η z) = decode η z := by
    funext t
    rcases le_total t 0 with ht|ht
    · rw [a.past _ ht,h.past _ ht]
    have g : advance K η (decode η z) t = z t * weight η t := (div_eq_iff (wp η t).ne').mp (eq t)
    rw [g]
    simp [decode,z0,max_eq_left ht,mul_comm]
  refine ⟨position (decode η z),decode η z,feedback K (position (decode η z)) (decode η z),
    h.path,h.path.cFeedback k,?_,fun t ht => h.path.integral k ht⟩
  intro t ht
  have e := h.dstep k η ht
  rw [fix] at e
  exact e
end BLTP
#print axioms BLTP.contract
#print axioms BLTP.existence

