import Feedback
noncomputable section
open MeasureTheory Set Filter Topology
namespace BLTP

def position (p : ℝ → ℝ) := primitive (speed ∘ p)

structure Input (p : ℝ → ℝ) : Prop where
  cp : Continuous p
  past : ∀ t, t ≤ 0 → p t = 0

variable {P K p q : ℝ → ℝ} {η t : ℝ}

theorem Input.path (h : Input p) : Path (position p) p := by
  have cv := cSpeed.comp h.cp
  refine ⟨h.cp, fun t => prim_deriv cv t, ?_⟩
  intro t ht
  refine ⟨?_,h.past t ht⟩
  unfold position primitive
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le ht]
  have e : (∫ y in Ioc t 0, (speed ∘ p) y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    simp [Function.comp,h.past y hy.2,speed]
  rw [e,neg_zero]

theorem Path.bounded {x : ℝ → ℝ} (h : Path x p) (k : Bessel P K) (ht : 0 ≤ t) :
    |feedback K x p t| ≤ lips t := by
  unfold feedback
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le (rho_int.const_mul (amp t)) ?_)
  · rw [integral_const_mul]; exact le_rfl
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  rw [Real.norm_eq_abs]
  exact h.major k ht hT

def rate (K : ℝ → ℝ) (η : ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  accel η (feedback K (position p) p (max t 0))

def advance (K : ℝ → ℝ) (η : ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  primitive (rate K η p) (max t 0)

theorem Input.crate (h : Input p) (k : Bessel P K) (η : ℝ) : Continuous (rate K η p) := by
  have cg : Continuous (fun y => feedback K (position p) p (max y 0)) :=
    (h.path.cFeedback k).comp_continuous (by fun_prop) (fun t => show (0:ℝ) ≤ max t 0 from le_max_right t 0)
  unfold rate accel
  exact continuous_const.mul (continuous_const.add cg)

theorem Input.step (h : Input p) (k : Bessel P K) (η : ℝ) : Input (advance K η p) := by
  constructor
  · exact (prim_cont (h.crate k η)).comp (continuous_id.max continuous_const)
  intro t ht
  rw [advance,max_eq_right ht,prim_zero]

theorem Input.dstep (h : Input p) (k : Bessel P K) (η : ℝ) (ht : 0 < t) :
    HasDerivAt (advance K η p) (accel η (feedback K (position p) p t)) t := by
  have e := prim_deriv (h.crate k η) t
  rw [show rate K η p t = accel η (feedback K (position p) p t) by
    rw [rate,max_eq_left ht.le]] at e
  apply e.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with y hy
  exact congrArg (primitive (rate K η p)) (max_eq_left (le_of_lt hy))

def coeff (η t : ℝ) := 8*η*(1+lips t)
def weight (η t : ℝ) := Real.exp (primitive (coeff η) t)
theorem wp (η t : ℝ) : 0 < weight η t := Real.exp_pos _
theorem dwgt (η t : ℝ) : HasDerivAt (weight η) (weight η t * coeff η t) t :=
  (prim_deriv (show Continuous (coeff η) by
    have := cLips
    unfold coeff
    fun_prop) t).exp
theorem cwgt (η : ℝ) : Continuous (weight η) :=
  continuous_iff_continuousAt.mpr fun t => (dwgt η t).continuousAt
theorem weight_mono (he : 1 ≤ η) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    weight η s ≤ weight η t := by
  apply rise hst (cwgt η).continuousOn
  intro y hy _
  have ep : 0 < η := by linarith
  have lp := lips_nn (hs.trans hy.le)
  refine ⟨_,dwgt η y,mul_nonneg (wp _ _).le ?_⟩
  unfold coeff
  positivity

theorem one_weight (he : 1 ≤ η) (ht : 0 ≤ t) : 1 ≤ weight η t := by
  have e := weight_mono he le_rfl ht
  simpa [weight,prim_zero] using e

theorem cmp {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (z : f 0 = 0)
    (b : 0 ≤ g 0) (ht : 0 ≤ t)
    (step : ∀ y, 0 < y → y < t → ∃ u v, HasDerivAt f u y ∧ HasDerivAt g v y ∧ |u| ≤ v) :
    |f t| ≤ g t := by
  have pos : g 0 + f 0 ≤ g t + f t := by
    apply rise (f:=fun y => g y+f y) ht (by fun_prop)
    intro y hy hu
    obtain ⟨u,v,du,dv,m⟩ := step y hy hu
    exact ⟨_,dv.fun_add du,by linarith [(abs_le.mp m).1]⟩
  have neg : g 0 - f 0 ≤ g t - f t := by
    apply rise (f:=fun y => g y-f y) ht (by fun_prop)
    intro y hy hu
    obtain ⟨u,v,du,dv,m⟩ := step y hy hu
    exact ⟨_,dv.fun_sub du,by linarith [(abs_le.mp m).2]⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Input.weighted (h : Input p) (k : Bessel P K) (he : 1 ≤ η) (ht : 0 ≤ t) :
    |advance K η p t| ≤ weight η t := by
  have u := h.step k η
  apply cmp u.cp (cwgt η) (u.past _ le_rfl) (wp _ _).le ht
  intro y hy _
  refine ⟨_,_,h.dstep k η hy,dwgt η y,?_⟩
  have z := h.path.bounded k hy.le
  have ep : 0 < η := by linarith
  unfold accel coeff
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*η)]
  have s := (abs_add_le (1/10) (feedback K (position p) p y)).trans (add_le_add le_rfl z)
  norm_num at s
  apply (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 2*η)).trans
  have l := lips_nn hy.le
  have j := mul_le_mul_of_nonneg_right (one_weight he hy.le)
    (show 0 ≤ 8*η*(1+lips y) by positivity)
  nlinarith

end BLTP
#print axioms BLTP.Input.path
#print axioms BLTP.Input.weighted

