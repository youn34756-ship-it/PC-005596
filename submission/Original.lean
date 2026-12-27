import Dimensional
noncomputable section
open Set Filter Topology
namespace BLTP
variable {κ c m e E : ℝ} {η : ℝ} {x p q v G : ℝ → ℝ}

def Scaling (κ c m e E : ℝ) (η : ℝ) : Prop :=
  ∀ z, |e*E| - e^2*κ^2*(orientation*z) =
    (m*orientation*c)*(accel η z * (κ*c))

theorem Solution.restore (h : Solution (S 2) η x p G) (hk : 0 < κ) (hc : 0 < c)
    (sc : Scaling κ c m e E η) :
    MotionLaw κ c m e E (physical κ c x) (velocity κ c p) := by
  refine ⟨?_,h.toPath.physical_deriv hk c,?_,?_,?_⟩
  · have cs := cSpeed.comp h.cp
    exact continuous_const.mul (cs.comp (by fun_prop : Continuous (fun t : ℝ => κ*c*t)))
  · intro t
    simp only [velocity,abs_mul,abs_neg,abs_of_pos hc]
    exact (mul_lt_of_lt_one_right hc (subluminal _))
  · intro t ht
    obtain ⟨a,b⟩ := h.rest _ (mul_nonpos_of_nonneg_of_nonpos (mul_pos hk hc).le ht)
    simp [physical,velocity,a,b,speed]
  · intro t ht
    have hp := mul_pos (mul_pos hk hc) ht
    have i := h.toPath.history hk hc ht.le
    rw [h.value regular hp.le] at i
    refine ⟨_,i,?_⟩
    rw [scale_momentum hc,sc]
    have d : HasDerivAt (fun y => κ*c*y) (κ*c) t := by
      simpa using (hasDerivAt_id' t).const_mul (κ*c)
    exact ((h.eqn _ hp).comp t d).const_mul _

theorem MotionLaw.reduce (h : MotionLaw κ c m e E q v) (hk : 0 < κ) (hc : 0 < c)
    (hm : m ≠ 0) (sc : Scaling κ c m e E η) :
    ∃ x p, Solution (S 2) η x p (feedback (S 2) x p) ∧
      physical κ c x = q ∧ velocity κ c p = v := by
  obtain ⟨x,p,hp,rfl,rfl⟩ := h.normalize hk hc
  refine ⟨x,p,⟨hp,hp.cFeedback regular,?_,fun _ ht => hp.integral regular ht⟩,rfl,rfl⟩
  intro u hu
  let a := κ*c
  let b := m*orientation*c
  have ha : 0 < a := mul_pos hk hc
  have hb : b ≠ 0 := by unfold b orientation; exact mul_ne_zero (mul_ne_zero hm (by norm_num)) hc.ne'
  obtain ⟨I,hi,hd⟩ := h.law (u/a) (div_pos hu ha)
  have i := tendsto_nhds_unique hi (hp.history hk hc (div_pos hu ha).le)
  rw [i,sc,scale_momentum hc,show κ*c*(u/a)=u by change a*(u/a)=u; field_simp] at hd
  have d := (hd.comp u ((hasDerivAt_id' u).div_const a)).div_const b
  have eq : (fun y => ((fun t => b*p (κ*c*t)) ∘ (fun z => z/a)) y / b) = p := by
    funext y
    change b*p (a*(y/a))/b = p y
    rw [show a*(y/a)=y by field_simp]
    field_simp
  change HasDerivAt (fun y => ((fun t => b*p (κ*c*t)) ∘ (fun z => z/a)) y / b)
    (b*(accel η (feedback (S 2) x p u)*a)*(1/a)/b) u at d
  rw [eq] at d
  apply d.congr_deriv
  field_simp

theorem physical_unique
    (hk : 0 < κ) (hc : 0 < c) (hm : m ≠ 0) (sc : Scaling κ c m e E η)
    (uniq : ∀ y w H, Solution (S 2) η y w H → x = y ∧ p = w ∧ EqOn G H (Ici 0))
    (q v : ℝ → ℝ) (g : MotionLaw κ c m e E q v) :
    q = physical κ c x ∧ v = velocity κ c p := by
  obtain ⟨y,w,hy,rfl,rfl⟩ := g.reduce hk hc hm sc
  obtain ⟨rfl,rfl,_⟩ := uniq y w _ hy
  exact ⟨rfl,rfl⟩

theorem negative_mass {κ c m e E : ℝ} (hk : 0 < κ) (hc : 0 < c) (hm : m < 0)
    (hE : |E| = 0.1*|e| *κ^2) (he : 1 ≤ κ*e^2/(2*|m| *c^2)) :
    ∃ q v, MotionLaw κ c m e E q v ∧
      (∀ y w, MotionLaw κ c m e E y w → y = q ∧ w = v) ∧
      (∀ t, 0 < t → deriv q t < 0) ∧ Tendsto (deriv q) atTop (𝓝 (-c)) := by
  have sc : Scaling κ c m e E (κ*e^2/(2*|m| *c^2)) := by
    intro z
    rw [abs_mul,hE,abs_of_neg hm]
    unfold orientation accel
    have ne := hm.ne
    field_simp
    linear_combination sq_abs e
  obtain ⟨x,p,G,h,u,a⟩ := full he
  refine ⟨_,_,h.restore hk hc sc,physical_unique hk hc hm.ne sc u,?_⟩
  have d : deriv (physical κ c x) = velocity κ c p :=
    funext fun t => (h.toPath.physical_deriv hk c t).deriv
  rw [d]
  exact ⟨fun t ht => ((a κ c hk hc).2.1 t ht).2,(a κ c hk hc).2.2⟩

theorem pc5596_physical :
    ∃ ε : ℝ, 0 < ε ∧ ∀ κ c m e E : ℝ, 0 < κ → 0 < c → m < 0 → e ≠ 0 →
      |E| = 0.1*|e| *κ^2 → 1 < κ*e^2/(2*|m| *c^2) → κ*e^2/(2*|m| *c^2) < 1+ε →
      ∃ q v, MotionLaw κ c m e E q v ∧
        (∀ y w, MotionLaw κ c m e E y w → y = q ∧ w = v) ∧
        (∀ t, 0 < t → deriv q t < 0) ∧ Tendsto (deriv q) atTop (𝓝 (-c)) := by
  exact ⟨1,one_pos,fun _ _ _ _ _ hk hc hm _ hE he _ => negative_mass hk hc hm hE he.le⟩

#print axioms negative_mass
#print axioms pc5596_physical
end BLTP
