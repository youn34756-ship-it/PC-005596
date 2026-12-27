import PC5596
noncomputable section
open Set Filter Topology MeasureTheory
namespace BLTP

def orientation : ℝ := -1

/-- First-kind Bessel function of order two, by its entire power series. -/
def J₂ (z : ℝ) := ∑' n, z^2 * term 2 n z
theorem factor_J₂ (z : ℝ) : J₂ z = z^2 * S 2 z := by
  rw [J₂, S, tsum_mul_left]

def separation (c : ℝ) (q : ℝ → ℝ) (t s : ℝ) :=
  Real.sqrt (c^2*(t-s)^2-(q t-q s)^2)
def historyDensity (κ c : ℝ) (q v : ℝ → ℝ) (t s : ℝ) :=
  J₂ (κ*separation c q t s) / (separation c q t s)^2 *
    (q t-q s-(t-s)*v s)*c
def momentum (m c : ℝ) (v : ℝ → ℝ) (t : ℝ) :=
  m*v t / Real.sqrt (1-(v t)^2/c^2)

/-- The full longitudinal equation, in physical time. The improper integral
runs through the entire electrostatic prehistory. -/
structure MotionLaw (κ c m e E : ℝ) (q v : ℝ → ℝ) : Prop where
  cv : Continuous v
  dq : ∀ t, HasDerivAt q (v t) t
  slow : ∀ t, |v t| < c
  rest : ∀ t, t ≤ 0 → q t = 0 ∧ v t = 0
  law : ∀ t, 0 < t → ∃ I : ℝ,
    Tendsto (fun a => ∫ s in a..t, historyDensity κ c q v t s) atBot (𝓝 I) ∧
    HasDerivAt (momentum m c v) (|e*E| - e^2*κ^2*I) t

variable {κ c m e E t s : ℝ} {x p q v G : ℝ → ℝ}

theorem scale_dist (hk : 0 < κ) (c t s : ℝ) (x : ℝ → ℝ) :
    dist x (κ*c*t) (κ*c*(t-s)) = κ*separation c (physical κ c x) t s := by
  have a : (κ*c*(t-s))^2-gap x (κ*c*t) (κ*c*(t-s))^2 =
      κ^2*(c^2*(t-s)^2-(physical κ c x t-physical κ c x s)^2) := by
    unfold gap physical
    rw [show κ*c*t-κ*c*(t-s)=κ*c*s by ring]
    field_simp
    ring
  rw [dist,a,Real.sqrt_mul (sq_nonneg κ),Real.sqrt_sq hk.le,separation]

theorem Path.scale_density (h : Path x p) (hk : 0 < κ) (hc : 0 < c) (hs : s ≤ t) :
    historyDensity κ c (physical κ c x) (velocity κ c p) t s =
    orientation*(κ*c)*F (S 2) x p (κ*c*t) (κ*c*(t-s)) := by
  rcases hs.eq_or_lt with rfl | lt
  · simp [historyDensity,F,gap]
  have hd : 0 < dist x (κ*c*t) (κ*c*(t-s)) :=
    Real.sqrt_pos.mpr (h.timelike _ (mul_pos (mul_pos hk hc) (sub_pos.mpr lt)))
  rw [scale_dist hk] at hd
  have hn := right_ne_zero_of_mul hd.ne'
  rw [historyDensity,F,scale_dist hk,factor_J₂,
    show (κ*separation c (physical κ c x) t s)^2 *
      S 2 (κ*separation c (physical κ c x) t s) /
      separation c (physical κ c x) t s ^ 2 =
      κ^2*S 2 (κ*separation c (physical κ c x) t s) by field_simp]
  unfold gap physical velocity orientation
  rw [show κ*c*t-κ*c*(t-s)=κ*c*s by ring]
  field_simp
  ring

theorem Path.history (h : Path x p) (hk : 0 < κ) (hc : 0 < c) (ht : 0 ≤ t) :
    Tendsto (fun a => ∫ s in a..t,
      historyDensity κ c (physical κ c x) (velocity κ c p) t s)
      atBot (𝓝 (orientation*feedback (S 2) x p (κ*c*t))) := by
  have pos := mul_pos hk hc
  have lim : Tendsto (fun a => κ*c*(t-a)) atBot atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_le_atBot (t-b/(κ*c))] with a ha
    exact (div_le_iff₀' pos).mp (by linarith)
  have i := intervalIntegral_tendsto_integral_Ioi 0
    (h.fint regular (mul_nonneg pos.le ht)) lim
  apply (i.const_mul orientation).congr'
  filter_upwards [eventually_le_atBot t] with a ha
  let f := F (S 2) x p (κ*c*t)
  change orientation*(∫ y in (0:ℝ)..κ*c*(t-a), f y) = _
  have eq : (∫ s in a..t, historyDensity κ c (physical κ c x) (velocity κ c p) t s) =
      ∫ s in a..t, orientation*(κ*c)*f (κ*c*(t-s)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ha] at hs
    exact h.scale_density hk hc hs.2
  rw [eq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun y => f (κ*c*y)) t,
    intervalIntegral.integral_comp_mul_left f pos.ne',sub_self,mul_zero,smul_eq_mul]
  field_simp

theorem scale_momentum (hc : 0 < c) (κ m : ℝ) (p : ℝ → ℝ) :
    momentum m c (velocity κ c p) = fun t => (m*orientation*c)*p (κ*c*t) := by
  funext t
  let u := p (κ*c*t)
  have gu := gpos u
  have a : 1-velocity κ c p t ^ 2/c^2 = (1/gamma u)^2 := by
    unfold velocity speed
    change 1-(-c*(u/gamma u))^2/c^2 = _
    field_simp
    nlinarith [gsq u]
  rw [momentum,a,Real.sqrt_sq (by positivity)]
  change m*(-c*(u/gamma u))/(1/gamma u) = m*orientation*c*u
  unfold orientation
  field_simp

def liftSpeed (w : ℝ) := w / Real.sqrt (1-w^2)

theorem speed_lift {w : ℝ} (hw : |w| < 1) : speed (liftSpeed w) = w := by
  have pos : 0 < 1-w^2 := by nlinarith [sq_abs w,abs_nonneg w]
  have sp := Real.sqrt_pos.mpr pos
  have eq : gamma (liftSpeed w) = 1 / Real.sqrt (1-w^2) := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
    unfold liftSpeed
    field_simp
    nlinarith [Real.sq_sqrt pos.le]
  rw [speed,eq,liftSpeed]
  field_simp

theorem MotionLaw.normalize (h : MotionLaw κ c m e E q v) (hk : 0 < κ) (hc : 0 < c) :
    ∃ x p, Path x p ∧ physical κ c x = q ∧ velocity κ c p = v := by
  let a := κ*c
  have ha : 0 < a := mul_pos hk hc
  let w := fun u => orientation*v (u/a)/c
  have bound : ∀ u, |w u| < 1 := by
    intro u
    unfold w
    rw [abs_div,abs_mul,abs_of_pos hc,div_lt_iff₀ hc]
    simpa [orientation] using h.slow (u/a)
  let p := fun u => liftSpeed (w u)
  have ep : ∀ u, speed (p u) = w u := fun u => speed_lift (bound u)
  refine ⟨fun u => orientation*κ*q (u/a),p,⟨?_,?_,?_⟩,?_,?_⟩
  · have cv := h.cv
    have cw : Continuous w := by unfold w; fun_prop
    apply cw.div (by fun_prop)
    intro u
    exact (Real.sqrt_pos.mpr (by nlinarith [bound u,abs_nonneg (w u),sq_abs (w u)])).ne'
  · intro u
    rw [ep]
    apply (((h.dq (u/a)).comp u ((hasDerivAt_id' u).div_const a)).const_mul
      (orientation*κ)).congr_deriv
    unfold w a
    field_simp
  · intro u hu
    obtain ⟨hq,hv⟩ := h.rest (u/a) (div_nonpos_of_nonpos_of_nonneg hu ha.le)
    simp [p,w,liftSpeed,hq,hv]
  · funext u
    simp only [physical]
    rw [show κ*c*u/a = u by change a*u/a=u; field_simp]
    unfold orientation
    field_simp
  · funext u
    rw [velocity,ep]
    unfold w
    rw [show κ*c*u/a = u by change a*u/a=u; field_simp]
    unfold orientation
    field_simp
end BLTP
