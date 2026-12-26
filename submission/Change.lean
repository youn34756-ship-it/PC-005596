import Lag
noncomputable section
open Set Filter Topology
namespace BLTP

variable {x p K : ℝ → ℝ} {t T a : ℝ}

theorem Path.wLag (h : Path x p) (ha : HasDerivAt p a (t-T)) :
    HasDerivAt (W x p t) (L x p t T*a) T := by
  have dp : HasDerivAt (fun y => p (t-y)) (-a) T := by
    apply (ha.comp T ((hasDerivAt_id' T).const_sub t)).congr_deriv
    ring
  have dg : HasDerivAt (fun y => gamma (p (t-y))) (-a*speed (p (t-T))) T := by
    apply (((dp.fun_pow 2).const_add 1).sqrt (by dsimp; positivity)).congr_deriv
    unfold speed gamma
    ring
  apply ((dg.fun_mul (h.dgap _ _)).fun_sub ((hasDerivAt_id' T).fun_mul dp)).congr_deriv
  have gn := gpos (p (t-T))
  unfold L speed
  field_simp
  ring

theorem Path.radical (h : Path x p) (t : ℝ) (ht : 0 < T) :
    Real.sqrt ((D x t T)^2+(W x p t T)^2) = gamma (p (t-T))*L x p t T := by
  have g := gpos (p (t-T))
  have l := h.lpos t ht
  have e : gamma (p (t-T))*L x p t T =
      gamma (p (t-T))*T - gap x t T*p (t-T) := by
    unfold L speed
    field_simp
  have a : (D x t T)^2+(W x p t T)^2 = (gamma (p (t-T))*L x p t T)^2 := by
    rw [D_eq _ _ ht.le,dist,Real.sq_sqrt (h.timelike t ht).le,e]
    unfold W
    linear_combination ((gap x t T)^2 - T^2)*gsq (p (t-T))
  rw [a,Real.sqrt_sq (mul_nonneg g.le l.le)]

theorem Path.fLag (h : Path x p) (K : ℝ → ℝ) (t : ℝ) (ht : 0 < T) :
    F K x p t T * (L x p t T / D x t T)⁻¹ =
    D x t T * K (D x t T) * (W x p t T / Real.sqrt ((D x t T)^2+(W x p t T)^2)) := by
  rw [h.radical t ht, F, ← D_eq _ _ ht.le]
  have g := gpos (p (t-T))
  have l := h.lpos t ht
  unfold W speed
  field_simp

/-- Exact self-force as an ordinary improper integral in the time lag.
The primitive fixes both the lower endpoint and the limiting value. -/
def IntegralForce (K x p : ℝ → ℝ) (t G : ℝ) : Prop :=
  ∃ J : ℝ → ℝ, ContinuousOn J (Ici 0) ∧ J 0 = 0 ∧
    (∀ T, 0 < T → HasDerivAt J (F K x p t T) T) ∧ Tendsto J atTop (𝓝 G)

theorem Path.change (h : Path x p) {G : ℝ} (ht : 0 ≤ t)
    (ha : ∀ s, 0 < s → s < t → ∃ a, 1/10 ≤ a ∧ HasDerivAt p a s)
    (hf : IntegralForce K x p t G) : ∃ d w I, History K d w I G := by
  obtain ⟨J,cj,j0,dj,lim⟩ := hf
  let e := h.iso t
  have e0 : e 0 = 0 := by change D x t 0 = 0; simp [D]
  have z : e.symm 0 = 0 := by exact (congrArg (⇑e.symm) e0.symm).trans (e.symm_apply_apply 0)
  have pos : ∀ y, 0 < y → 0 < e.symm y := fun _ hy => z ▸ e.symm.strictMono hy
  have inv : ∀ y, 0 < y → HasDerivAt (⇑e.symm)
      (L x p t (e.symm y) / D x t (e.symm y))⁻¹ y := by
    intro y hy
    have u := pos y hy
    exact HasDerivAt.of_local_left_inverse (f:=D x t) e.symm.continuous.continuousAt (h.dD t u)
      (div_pos (h.lpos t u) (h.dpos t u)).ne' (Eventually.of_forall e.apply_symm_apply)
  refine ⟨e t, W x p t ∘ e.symm, J ∘ e.symm, ?_⟩
  constructor
  · exact e0 ▸ e.monotone ht
  · have cx := h.cx
    have cp := h.cp
    exact (show Continuous (W x p t) by unfold W gap gamma; fun_prop).comp
      e.symm.continuous |>.continuousOn
  · exact cj.comp e.symm.continuous.continuousOn (fun y hy => by
      show 0 ≤ e.symm y
      exact z ▸ e.symm.monotone (show 0 ≤ y from hy))
  · simp [Function.comp,z,W,gap]
  · simp [Function.comp,z,j0]
  · intro y hy hd
    have u := pos y hy
    have v : e.symm y < t := e.symm_apply_lt.mpr hd
    obtain ⟨a,a0,da⟩ := ha (t-e.symm y) (sub_pos.mpr v) (by linarith)
    refine ⟨a,a0,?_⟩
    apply ((h.wLag da).comp y (inv y hy)).congr_deriv
    have l := h.lpos t u
    rw [show D x t (e.symm y) = y from e.apply_symm_apply y]
    field_simp
  · intro y hy
    have past : ∀ T, t ≤ T → W x p t T = x t := by
      intro T hT
      obtain ⟨a,b⟩ := h.rest _ (sub_nonpos.mpr hT)
      simp [W,gap,a,b,gamma]
    simp only [Function.comp_apply,e.symm_apply_apply,past t le_rfl]
    exact past _ (e.le_symm_apply.mpr hy)
  · intro y hy
    apply ((dj _ (pos y hy)).comp y (inv y hy)).congr_deriv
    rw [h.fLag K t (pos y hy), show D x t (e.symm y) = y from e.apply_symm_apply y]
    rfl
  · exact lim.comp e.symm.tendsto_atTop
end BLTP
#print axioms BLTP.Path.wLag
#print axioms BLTP.Path.fLag
#print axioms BLTP.Path.change

