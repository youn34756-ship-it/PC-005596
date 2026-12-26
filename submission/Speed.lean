import Lag
noncomputable section
open Set Filter Topology
namespace BLTP

theorem speed_lip (p q : ℝ) : |speed p-speed q| ≤ |p-q| := by
  have aux : ∀ a b : ℝ, a < b → |speed b-speed a| ≤ |b-a| := by
    intro a b hab
    have ds : ∀ y, HasDerivAt speed (1/(gamma y)^3) y := by
      intro y
      have gp := gpos y
      have gg : HasDerivAt gamma (y/gamma y) y := by
        apply ((((hasDerivAt_id' y).fun_pow 2).const_add 1).sqrt
          (by dsimp; positivity)).congr_deriv
        unfold gamma
        ring
      apply ((hasDerivAt_id' y).div gg gp.ne').congr_deriv
      field_simp
      linear_combination gsq y
    obtain ⟨c,_,eq⟩ := exists_hasDerivAt_eq_slope speed (fun y => 1/(gamma y)^3)
      hab cSpeed.continuousOn (fun y _ => ds y)
    have u : 1 ≤ gamma c := by nlinarith [gsq c,gpos c]
    have r := one_le_pow₀ u (n:=3)
    have h : |1/(gamma c)^3| ≤ 1 := by
      rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
      simpa
    rw [eq,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne')),one_mul] at h
    exact h
  rcases lt_trichotomy p q with h|h|h
  · rw [abs_sub_comm (speed p),abs_sub_comm p]; exact aux p q h
  · simp [h]
  exact aux q p h

def jump (x p : ℝ → ℝ) (t T : ℝ) := gap x t T - T*speed (p (t-T))

variable {x p y q : ℝ → ℝ} {t T δ : ℝ}

theorem Path.gap_bound (h : Path x p) (ht : 0 ≤ t) (hT : 0 < T) : |gap x t T| ≤ t := by
  rcases le_total T t with e|e
  · exact (h.inside t hT).le.trans e
  rw [gap,(h.rest _ (sub_nonpos.mpr e)).1,sub_zero]
  rcases ht.eq_or_lt with a|a
  · subst t; simp [(h.rest 0 le_rfl).1]
  simpa [gap,(h.rest 0 le_rfl).1] using (h.inside t a).le

theorem Path.jump_bound (h : Path x p) (ht : 0 ≤ t) (hT : 0 < T) :
    |jump x p t T| ≤ 2*t := by
  apply le_trans (abs_sub _ _)
  have e := h.gap_bound ht hT
  rcases le_total T t with u|u
  · rw [abs_mul,abs_of_pos hT]
    linarith [mul_le_mul_of_nonneg_left (subluminal (p (t-T))).le hT.le]
  rw [(h.rest _ (sub_nonpos.mpr u)).2]
  simp only [speed,zero_div,mul_zero,abs_zero]
  linarith

theorem Path.difference (h : Path x p) (g : Path y q) (ht : 0 ≤ t) (hT : 0 < T)
    (hd : 0 ≤ δ) (e : ∀ s, s ≤ t → |p s-q s| ≤ δ) :
    |gap x t T-gap y t T| ≤ t*δ ∧ |jump x p t T-jump y q t T| ≤ 2*t*δ := by
  have step : ∀ s, s ≤ t → |speed (p s)-speed (q s)| ≤ δ :=
    fun s hs => (speed_lip _ _).trans (e s hs)
  let b := min T t
  have b0 : 0 ≤ b := le_min hT.le ht
  have bt : b ≤ t := min_le_right _ _
  have a : |gap x t b-gap y t b| ≤ t*δ := by
    rcases b0.eq_or_lt with u|u
    · rw [← u]; simp [gap,mul_nonneg ht hd]
    obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope
      (fun s => gap x t s-gap y t s) (fun s => speed (p (t-s))-speed (q (t-s)))
      u (by have := h.cx; have := g.cx; unfold gap; fun_prop)
      (fun s _ => (h.dgap t s).fun_sub (g.dgap t s))
    have j := step (t-c) (by linarith [hc.1])
    rw [eq] at j
    simp only [gap,sub_zero,sub_self] at j
    rw [abs_div,abs_of_pos u,div_le_iff₀ u] at j
    unfold gap
    exact j.trans (by nlinarith)
  have a' : |gap x t T-gap y t T| ≤ t*δ := by
    rcases le_total T t with u|u
    · simpa only [b,min_eq_left u] using a
    simp only [b,min_eq_right u,gap,sub_self,(h.rest _ le_rfl).1,(g.rest _ le_rfl).1] at a
    rw [gap,gap,(h.rest _ (sub_nonpos.mpr u)).1,(g.rest _ (sub_nonpos.mpr u)).1]
    exact a
  have m : |T*(speed (p (t-T))-speed (q (t-T)))| ≤ t*δ := by
    rcases le_total T t with u|u
    · rw [abs_mul,abs_of_pos hT]
      exact mul_le_mul u (step _ (by linarith)) (abs_nonneg _) ht
    rw [(h.rest _ (sub_nonpos.mpr u)).2,(g.rest _ (sub_nonpos.mpr u)).2]
    simp [mul_nonneg ht hd]
  refine ⟨a',?_⟩
  unfold jump
  rw [sub_sub_sub_comm,← mul_sub]
  exact (abs_sub _ _).trans (by linarith)

end BLTP
#print axioms BLTP.speed_lip
#print axioms BLTP.Path.difference

