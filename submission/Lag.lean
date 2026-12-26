import History
noncomputable section
open Set Filter Topology
namespace BLTP

def gamma (p : ℝ) := Real.sqrt (1+p^2)
def speed (p : ℝ) := p/gamma p

theorem gpos (p : ℝ) : 0 < gamma p := by unfold gamma; positivity
theorem gsq (p : ℝ) : (gamma p)^2 = 1+p^2 := Real.sq_sqrt (by positivity)
theorem subluminal (p : ℝ) : |speed p| < 1 := by
  unfold speed
  rw [abs_div, abs_of_pos (gpos p), div_lt_iff₀ (gpos p)]
  nlinarith [gsq p,gpos p,sq_abs p]
theorem cSpeed : Continuous speed := continuous_id.div (by unfold gamma; fun_prop)
  (fun x => (gpos x).ne')

structure Path (x p : ℝ → ℝ) : Prop where
  cp : Continuous p
  dx : ∀ s, HasDerivAt x (speed (p s)) s
  rest : ∀ s, s ≤ 0 → x s = 0 ∧ p s = 0

def gap (x : ℝ → ℝ) (t T : ℝ) := x t-x (t-T)
def dist (x : ℝ → ℝ) (t T : ℝ) := Real.sqrt (T^2-gap x t T ^ 2)
def D (x : ℝ → ℝ) (t T : ℝ) := if T ≤ 0 then T else dist x t T
def W (x p : ℝ → ℝ) (t T : ℝ) := gamma (p (t-T))*gap x t T-T*p (t-T)
def L (x p : ℝ → ℝ) (t T : ℝ) := T-gap x t T * speed (p (t-T))
def F (K x p : ℝ → ℝ) (t T : ℝ) :=
  K (dist x t T)*(gap x t T-T*speed (p (t-T)))

variable {x p : ℝ → ℝ} {t T : ℝ}

theorem Path.cx (h : Path x p) : Continuous x :=
  continuous_iff_continuousAt.mpr fun s => (h.dx s).continuousAt

theorem Path.dgap (h : Path x p) (t T : ℝ) :
    HasDerivAt (gap x t) (speed (p (t-T))) T := by
  apply (((h.dx (t-T)).comp T ((hasDerivAt_id' T).const_sub t)).const_sub (x t)).congr_deriv
  ring

theorem Path.inside (h : Path x p) (t : ℝ) (ht : 0 < T) : |gap x t T| < T := by
  have h1 : StrictMono (fun y => y + gap x t y) := by
    apply strictMono_of_deriv_pos
    intro y
    rw [((hasDerivAt_id' y).fun_add (h.dgap t y)).deriv]
    linarith [(abs_lt.mp (subluminal (p (t-y)))).1]
  have h2 : StrictMono (fun y => y - gap x t y) := by
    apply strictMono_of_deriv_pos
    intro y
    rw [((hasDerivAt_id' y).fun_sub (h.dgap t y)).deriv]
    linarith [(abs_lt.mp (subluminal (p (t-y)))).2]
  have a := h1 ht
  have b := h2 ht
  simp only [gap,sub_zero,sub_self,add_zero] at a b
  unfold gap
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem Path.timelike (h : Path x p) (t : ℝ) (ht : 0 < T) : 0 < T^2-gap x t T^2 := by
  nlinarith [h.inside t ht, sq_abs (gap x t T), abs_nonneg (gap x t T)]

theorem Path.lpos (h : Path x p) (t : ℝ) (ht : 0 < T) : 0 < L x p t T := by
  have q := mul_le_mul_of_nonneg_left (subluminal (p (t-T))).le (abs_nonneg (gap x t T))
  rw [← abs_mul, mul_one] at q
  exact sub_pos.mpr ((le_abs_self _).trans_lt (q.trans_lt (h.inside t ht)))

theorem D_eq (x : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ T) : D x t T = dist x t T := by
  rcases ht.eq_or_lt with h|h
  · subst T; simp [D,dist,gap]
  exact ite_eq_right (not_le.mpr h)

theorem Path.dpos (h : Path x p) (t : ℝ) (ht : 0 < T) : 0 < D x t T := by
  rw [D_eq _ _ ht.le]
  exact Real.sqrt_pos.2 (h.timelike t ht)

theorem Path.dD (h : Path x p) (t : ℝ) (ht : 0 < T) :
    HasDerivAt (D x t) (L x p t T / D x t T) T := by
  rw [D_eq _ _ ht.le]
  have e : HasDerivAt (dist x t) (L x p t T / dist x t T) T := by
    apply ((((hasDerivAt_id' T).fun_pow 2).fun_sub ((h.dgap t T).fun_pow 2)).sqrt
      (h.timelike t ht).ne').congr_deriv
    unfold L dist
    ring
  apply e.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with y hy
  exact D_eq _ _ (le_of_lt hy)

theorem Path.cD (h : Path x p) (t : ℝ) : Continuous (D x t) := by
  have cx := h.cx
  exact continuous_id.if_le (show Continuous (dist x t) by unfold dist gap; fun_prop)
    continuous_id continuous_const (by intro a ha; simp [ha,dist,gap])

theorem Path.dmono (h : Path x p) (t : ℝ) : StrictMono (D x t) := by
  have hs : StrictMonoOn (D x t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (h.cD t).continuousOn
    rw [interior_Ici]
    intro y hy
    rw [(h.dD t hy).deriv]
    exact div_pos (h.lpos t hy) (h.dpos t hy)
  intro a b hab
  rcases le_total 0 a with ha|ha
  · exact hs ha (ha.trans hab.le) hab
  rw [D,ite_eq_left ha]
  rcases le_or_gt b 0 with hb|hb
  · rw [D,ite_eq_left hb]; exact hab
  exact ha.trans_lt (h.dpos t hb)

theorem Path.onto (h : Path x p) (t : ℝ) : Function.Surjective (D x t) := by
  apply (h.cD t).surjective
  · have q : Tendsto (fun y : ℝ => Real.sqrt (y^2-(x t)^2)) atTop atTop :=
      by
        apply Real.tendsto_sqrt_atTop.comp (f:=fun y : ℝ => y^2-(x t)^2)
        rw [tendsto_atTop]
        intro b
        filter_upwards [eventually_ge_atTop (b+(x t)^2+1)] with y hy
        nlinarith [sq_nonneg (y-1)]
    apply q.congr'
    filter_upwards [eventually_ge_atTop t,eventually_ge_atTop (0:ℝ)] with y hy hy0
    rw [D_eq _ _ hy0,dist,gap,(h.rest _ (sub_nonpos.mpr hy)).1,sub_zero]
  apply tendsto_id.congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with y hy
  exact (ite_eq_left hy).symm

def Path.iso (h : Path x p) (t : ℝ) : ℝ ≃o ℝ :=
  (h.dmono t).orderIsoOfSurjective _ (h.onto t)

end BLTP
#print axioms BLTP.Path.inside
#print axioms BLTP.Path.dmono
#print axioms BLTP.Path.onto

