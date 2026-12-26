import Dominated
import Sign
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
open MeasureTheory Set Filter Topology
namespace BLTP

def primitive (f : ℝ → ℝ) (t : ℝ) := ∫ y in (0:ℝ)..t, f y

theorem prim_zero (f : ℝ → ℝ) : primitive f 0 = 0 := by simp [primitive]

theorem prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem prim_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (primitive f) :=
  continuous_iff_continuousAt.mpr fun t => (prim_deriv hf t).continuousAt

def feedback (K x p : ℝ → ℝ) (t : ℝ) := ∫ T in Ioi (0:ℝ), F K x p t T
def mass := ∫ T in Ioi (0:ℝ), rho T
def lips (t : ℝ) := amp t * mass

theorem rho_int : IntegrableOn rho (Ioi 0) := integrable_inv_one_add_sq.integrableOn
theorem rho_nn (t : ℝ) : 0 ≤ rho t := by unfold rho; positivity
theorem mass_nn : 0 ≤ mass := integral_nonneg rho_nn
theorem lips_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lips t :=
  mul_nonneg (by unfold amp; positivity) mass_nn
theorem cLips : Continuous lips := by unfold lips amp; fun_prop

variable {P K x p y q : ℝ → ℝ} {t δ : ℝ}

theorem Path.cF (h : Path x p) (k : Bessel P K) (t : ℝ) :
    Continuous (F K x p t) := by
  have cp := h.cp
  have cx := h.cx
  have ck := k.ck
  have cv := cSpeed
  unfold F dist gap
  fun_prop

theorem Path.fint (h : Path x p) (k : Bessel P K) (ht : 0 ≤ t) :
    IntegrableOn (F K x p t) (Ioi 0) := by
  apply (rho_int.const_mul (amp t)).mono' (h.cF k t).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  rw [Real.norm_eq_abs]
  exact h.major k ht hT

theorem Path.cFeedback (h : Path x p) (k : Bessel P K) :
    ContinuousOn (feedback K x p) (Ici 0) := by
  intro t ht
  have t0 : 0 ≤ t := ht
  have cont : ContinuousOn (feedback K x p) (Icc 0 (t+1)) := by
    apply continuousOn_of_dominated (F:=F K x p) (μ:=volume.restrict (Ioi 0))
      (fun y _ => (h.cF k y).aestronglyMeasurable) _ (rho_int.const_mul (amp (t+1)))
    · filter_upwards with T
      have cp := h.cp
      have cx := h.cx
      have ck := k.ck
      have cv := cSpeed
      unfold F dist gap
      fun_prop
    intro y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    rw [Real.norm_eq_abs]
    apply (h.major k hy.1 hT).trans
    apply mul_le_mul_of_nonneg_right _ (rho_nn T)
    have u := hy.1
    have v := hy.2
    unfold amp
    gcongr
  apply (cont t (show t ∈ Icc 0 (t+1) from ⟨ht,by linarith⟩)).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show t < t+1 by linarith))] with a ha hb
  exact ⟨ha,le_of_lt hb⟩

theorem Path.integral (h : Path x p) (k : Bessel P K) (ht : 0 ≤ t) :
    IntegralForce K x p t (feedback K x p t) :=
  ⟨primitive (F K x p t),(prim_cont (h.cF k t)).continuousOn,prim_zero _,
    fun T _ => prim_deriv (h.cF k t) T,
    intervalIntegral_tendsto_integral_Ioi 0 (h.fint k ht) tendsto_id⟩

theorem Path.lip (h : Path x p) (g : Path y q) (k : Bessel P K)
    (ht : 0 ≤ t) (hd : 0 ≤ δ) (e : ∀ s, s ≤ t → |p s-q s| ≤ δ) :
    |feedback K x p t-feedback K y q t| ≤ lips t*δ := by
  unfold feedback
  rw [← integral_sub (h.fint k ht) (g.fint k ht),← Real.norm_eq_abs]
  have q1 := rho_int.const_mul (amp t*δ)
  apply le_trans (norm_integral_le_of_norm_le q1 ?_)
  · rw [integral_const_mul]
    unfold lips mass
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  rw [Real.norm_eq_abs]
  exact h.diffF g k ht hT hd e

end BLTP
#print axioms BLTP.Path.cFeedback
#print axioms BLTP.Path.integral
#print axioms BLTP.Path.lip

