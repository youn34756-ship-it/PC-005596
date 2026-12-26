import Existence
noncomputable section
open MeasureTheory Set Filter Topology
namespace BLTP

theorem determined {u v : ℝ → ℝ} (a : Continuous u) (b : Continuous v)
    (rest : ∀ t, t ≤ 0 → u t = v t)
    (d : ∀ t, 0 < t → ∃ r, HasDerivAt u r t ∧ HasDerivAt v r t) : u = v := by
  funext t
  rcases le_total t 0 with ht|ht
  · exact rest _ ht
  have h : |u t-v t| ≤ 0 := by
    apply cmp (f:=fun y => u y-v y) (g:=fun _ => 0)
      (a.sub b) continuous_const (sub_eq_zero.mpr (rest _ le_rfl)) le_rfl ht
    intro y hy _
    obtain ⟨r,du,dv⟩ := d y hy
    exact ⟨_,_,du.fun_sub dv,hasDerivAt_const _ _,by simp⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

variable {P K x p G y q H : ℝ → ℝ} {η t : ℝ}

theorem Solution.input (h : Solution K η x p G) : Input p :=
  ⟨h.cp,fun _ hs => (h.rest _ hs).2⟩

theorem Solution.place (h : Solution K η x p G) : x = position p := by
  have a := h.input.path
  apply determined h.toPath.cx a.cx
  · intro t ht
    rw [(h.rest _ ht).1,(a.rest _ ht).1]
  exact fun t _ => ⟨_,h.dx t,a.dx t⟩

theorem Solution.value (h : Solution K η x p G) (k : Bessel P K) (ht : 0 ≤ t) :
    feedback K x p t = G t := by
  obtain ⟨J,cj,j0,dj,lim⟩ := h.integral t ht
  have e := integral_Ioi_of_hasDerivAt_of_tendsto (cj 0 (show (0:ℝ) ≤ 0 from le_rfl)) dj (h.toPath.fint k ht) lim
  rw [j0,sub_zero] at e
  exact e

theorem Solution.picard (h : Solution K η x p G) (k : Bessel P K) :
    advance K η p = p := by
  have a := h.input.step k η
  apply determined a.cp h.cp
  · intro t ht
    rw [a.past _ ht,h.input.past _ ht]
  intro t ht
  have e := h.input.dstep k η ht
  rw [← h.place,h.value k ht.le] at e
  exact ⟨_,e,h.eqn _ ht⟩

theorem Solution.encoded (h : Solution K η x p G) (k : Bessel P K) (he : 1 ≤ η) :
    ∃ z, Function.IsFixedPt (operator k he) z ∧ decode η z = p := by
  have bp : ∀ t, |p t/weight η t| ≤ 1 := by
    intro t
    rw [abs_div,abs_of_pos (wp _ _),div_le_iff₀ (wp _ _),one_mul]
    rcases le_total t 0 with ht|ht
    · rw [h.input.past _ ht,abs_zero]
      exact (wp _ _).le
    simpa only [h.picard k] using h.input.weighted k he ht
  let z : Space := BoundedContinuousFunction.mkOfBound
    ⟨fun t => p t/weight η t,h.cp.div (cwgt η) fun t => (wp η t).ne'⟩ 2
    (by
      intro a b
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans ((add_le_add (bp a) (bp b)).trans (by norm_num)))
  have eq : decode η z = p := by
    funext s
    rcases le_total s 0 with hs|hs
    · rw [(decoded η z).past _ hs,h.input.past _ hs]
    rw [decode,max_eq_left hs]
    change weight η s * (p s/weight η s-p 0/weight η 0) = p s
    rw [h.input.past _ le_rfl,zero_div,sub_zero,mul_div_cancel₀ _ (wp η s).ne']
  refine ⟨z,?_,eq⟩
  show operator k he z = z
  ext s
  change advance K η (decode η z) s / weight η s = p s / weight η s
  rw [eq,h.picard k]

theorem Solution.unique (h : Solution K η x p G) (g : Solution K η y q H)
    (k : Bessel P K) (he : 1 ≤ η) : x = y ∧ p = q ∧ EqOn G H (Ici 0) := by
  obtain ⟨z,hz,dz⟩ := h.encoded k he
  obtain ⟨u,hu,du⟩ := g.encoded k he
  have eq : p = q := dz.symm.trans ((congrArg (decode η)
    ((contract k he).fixedPoint_unique' hz hu)).trans du)
  have xy := h.place.trans ((congrArg position eq).trans g.place.symm)
  refine ⟨xy,eq,?_⟩
  intro s hs
  rw [← h.value k hs,← g.value k hs,xy,eq]

theorem Solution.terminal (h : Solution K η x p G) (k : Bessel P K) (he : 1 ≤ η)
    (c : ℝ) : Tendsto (fun s => -c*speed (p s)) atTop (𝓝 (-c)) := by
  have l : Tendsto (fun s : ℝ => 1-10/s) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=(10:ℝ))).div_atTop (tendsto_id (α:=ℝ)))
  have e : Tendsto (fun s => speed (p s)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds _
      (Eventually.of_forall (fun s => (abs_lt.mp (subluminal _)).2.le))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have a := h.growth k he hs.le
    have gp := gpos (p s)
    have b : gamma (p s) ≤ 1+p s := by nlinarith [gsq (p s)]
    have d : p s ≤ gamma (p s) := by nlinarith [gsq (p s)]
    unfold speed
    field_simp
    nlinarith
  simpa using e.const_mul (-c)
end BLTP
#print axioms BLTP.Solution.unique
#print axioms BLTP.Solution.terminal

