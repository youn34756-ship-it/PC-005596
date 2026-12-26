import Unique
import Series
noncomputable section
open Set Filter Topology
namespace BLTP

/-- Restoring the original coordinate directed along the applied force. -/
def physical (κ c : ℝ) (x : ℝ → ℝ) (s : ℝ) := -x (κ*c*s)/κ
def velocity (κ c : ℝ) (p : ℝ → ℝ) (s : ℝ) := -c*speed (p (κ*c*s))

theorem Path.physical_deriv {x p : ℝ → ℝ} (h : Path x p)
    {κ : ℝ} (hk : 0 < κ) (c s : ℝ) :
    HasDerivAt (physical κ c x) (velocity κ c p s) s := by
  apply ((((h.dx (κ*c*s)).comp s ((hasDerivAt_id' s).const_mul (κ*c))).fun_neg).div_const
    κ).congr_deriv
  unfold velocity
  field_simp

/-- The normalized exact equation, with the kernel given by its series.
Existence, uniqueness, strict negativity in physical units, and terminal limit. -/
theorem full {η : ℝ} (he : 1 ≤ η) :
    ∃ x p G, Solution (S 2) η x p G ∧
    (∀ y q H, Solution (S 2) η y q H → x = y ∧ p = q ∧ EqOn G H (Ici 0)) ∧
    ∀ κ c : ℝ, 0 < κ → 0 < c →
      (∀ s, s ≤ 0 → physical κ c x s = 0) ∧
      (∀ s, 0 < s → HasDerivAt (physical κ c x) (velocity κ c p s) s ∧
        velocity κ c p s < 0) ∧ Tendsto (velocity κ c p) atTop (𝓝 (-c)) := by
  obtain ⟨x,p,G,h⟩ := existence regular he
  refine ⟨x,p,G,h,fun y q H g => h.unique g regular he,?_⟩
  intro κ c hk hc
  refine ⟨?_,?_,?_⟩
  · intro s hs
    rw [physical,(h.rest _ (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ κ*c) hs)).1]
    simp
  · intro s hs
    exact ⟨h.toPath.physical_deriv hk c s,
      h.sign regular he hc (show 0 < κ*c*s by positivity)⟩
  have u : Tendsto (fun s : ℝ => κ*c*s) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b/(κ*c))] with s hs
    exact (div_le_iff₀' (by positivity : 0 < κ*c)).mp hs
  exact (h.terminal regular he c).comp u

/-- PC-5596. The requested interval admits epsilon = 1.
The inequalities are strict for every positive physical time. -/
theorem pc5596 :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 1 < η → η < 1 + ε →
      (∃ x p G, Solution (S 2) η x p G) ∧
      ∀ x p G, Solution (S 2) η x p G → ∀ κ c : ℝ, 0 < κ → 0 < c →
        ∀ s, 0 < s → deriv (physical κ c x) s < 0 := by
  refine ⟨1,one_pos,?_⟩
  intro η he _
  refine ⟨existence regular he.le,?_⟩
  intro x p G h κ c hk hc s hs
  rw [(h.toPath.physical_deriv hk c s).deriv]
  exact h.sign regular he.le hc (show 0 < κ*c*s by positivity)
end BLTP
#print axioms BLTP.full
#print axioms BLTP.pc5596

