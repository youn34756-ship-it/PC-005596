import Kernel
noncomputable section
namespace BLTP

/-! Rational barriers for the regular Bessel system. The order of
comparison alternates when passing from K to P. -/

def polyP0 (_x : ℝ) : ℝ := 1/2
def polyK0 (_x : ℝ) : ℝ := 1/8
def p1 (x : ℝ) : ℝ := 1/2 - x^2/16
def k1 (x : ℝ) : ℝ := 1/8 - x^2/96
def p2 (x : ℝ) : ℝ := 1/2 - x^2/16 + x^4/384
def k2 (x : ℝ) : ℝ := 1/8 - x^2/96 + x^4/3072
def p3 (x : ℝ) : ℝ := 1/2 - x^2/16 + x^4/384 - x^6/18432
def k3 (x : ℝ) : ℝ := 1/8 - x^2/96 + x^4/3072 - x^6/184320
def p4 (x : ℝ) : ℝ := 1/2 - x^2/16 + x^4/384 - x^6/18432 + x^8/1474560
def k4 (x : ℝ) : ℝ := 1/8 - x^2/96 + x^4/3072 - x^6/184320 + x^8/17694720
def p5 (x : ℝ) : ℝ := 1/2 - x^2/16 + x^4/384 - x^6/18432 + x^8/1474560 - x^10/176947200
def k5 (x : ℝ) : ℝ := 1/8 - x^2/96 + x^4/3072 - x^6/184320 + x^8/17694720 - x^10/2477260800
def p6 (x : ℝ) : ℝ := 1/2 - x^2/16 + x^4/384 - x^6/18432 + x^8/1474560 - x^10/176947200 + x^12/29727129600
def k6 (x : ℝ) : ℝ := 1/8 - x^2/96 + x^4/3072 - x^6/184320 + x^8/17694720 - x^10/2477260800 + x^12/475634073600
def p7 (x : ℝ) : ℝ := 1/2 - x^2/16 + x^4/384 - x^6/18432 + x^8/1474560 - x^10/176947200 + x^12/29727129600 - x^14/6658877030400

private theorem dpolyK0 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*polyK0 y) (x^3*polyP0 x) x := by
  unfold polyK0 polyP0
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul (hasDerivAt_const x (1/8:ℝ))).congr_deriv
  ring

private theorem dp1 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p1 (-x*polyK0 x) x := by
  unfold p1 polyK0
  apply ((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).congr_deriv
  ring

private theorem dk1 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*k1 y) (x^3*p1 x) x := by
  unfold k1 p1
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul ((hasDerivAt_const x (1/8:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 96))).congr_deriv
  ring

private theorem dp2 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p2 (-x*k1 x) x := by
  unfold p2 k1
  apply (((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 384)).congr_deriv
  ring

private theorem dk2 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*k2 y) (x^3*p2 x) x := by
  unfold k2 p2
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul (((hasDerivAt_const x (1/8:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 96)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 3072))).congr_deriv
  ring

private theorem dp3 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p3 (-x*k2 x) x := by
  unfold p3 k2
  apply ((((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 384)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 18432)).congr_deriv
  ring

private theorem dk3 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*k3 y) (x^3*p3 x) x := by
  unfold k3 p3
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul ((((hasDerivAt_const x (1/8:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 96)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 3072)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 184320))).congr_deriv
  ring

private theorem dp4 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p4 (-x*k3 x) x := by
  unfold p4 k3
  apply (((((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 384)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 18432)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 1474560)).congr_deriv
  ring

private theorem dk4 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*k4 y) (x^3*p4 x) x := by
  unfold k4 p4
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul (((((hasDerivAt_const x (1/8:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 96)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 3072)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 184320)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 17694720))).congr_deriv
  ring

private theorem dp5 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p5 (-x*k4 x) x := by
  unfold p5 k4
  apply ((((((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 384)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 18432)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 1474560)).fun_sub (((hasDerivAt_id' x).fun_pow 10).div_const 176947200)).congr_deriv
  ring

private theorem dk5 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*k5 y) (x^3*p5 x) x := by
  unfold k5 p5
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul ((((((hasDerivAt_const x (1/8:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 96)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 3072)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 184320)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 17694720)).fun_sub (((hasDerivAt_id' x).fun_pow 10).div_const 2477260800))).congr_deriv
  ring

private theorem dp6 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p6 (-x*k5 x) x := by
  unfold p6 k5
  apply (((((((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 384)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 18432)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 1474560)).fun_sub (((hasDerivAt_id' x).fun_pow 10).div_const 176947200)).fun_add (((hasDerivAt_id' x).fun_pow 12).div_const 29727129600)).congr_deriv
  ring

private theorem dk6 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*k6 y) (x^3*p6 x) x := by
  unfold k6 p6
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul (((((((hasDerivAt_const x (1/8:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 96)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 3072)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 184320)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 17694720)).fun_sub (((hasDerivAt_id' x).fun_pow 10).div_const 2477260800)).fun_add (((hasDerivAt_id' x).fun_pow 12).div_const 475634073600))).congr_deriv
  ring

private theorem dp7 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p7 (-x*k6 x) x := by
  unfold p7 k6
  apply ((((((((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 384)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 18432)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 1474560)).fun_sub (((hasDerivAt_id' x).fun_pow 10).div_const 176947200)).fun_add (((hasDerivAt_id' x).fun_pow 12).div_const 29727129600)).fun_sub (((hasDerivAt_id' x).fun_pow 14).div_const 6658877030400)).congr_deriv
  ring

variable {P K : ℝ → ℝ}

theorem Bessel.first (h : Bessel P K) :
    Bounds p1 P ∧ Bounds k1 K ∧ Bounds K polyK0 := by
  have hpolyP0 : Bounds P polyP0 := fun _ hx => (h.initial hx).1
  have hpolyK0 := compareK h.ck (by unfold polyK0; fun_prop) h.weighted dpolyK0 (by norm_num [polyK0,h.k0]) hpolyP0
  have hp1 := compareP (by unfold p1; fun_prop) h.cp dp1 h.dp (by norm_num [p1,h.p0]) hpolyK0
  have hk1 := compareK (by unfold k1; fun_prop) h.ck dk1 h.weighted (by norm_num [k1,h.k0]) hp1
  exact ⟨hp1,hk1,hpolyK0⟩

theorem Bessel.bracket (h : Bessel P K) :
    Bounds k5 K ∧ Bounds K k6 ∧ Bounds p7 P ∧ Bounds P p6 := by
  have hk1 := h.first.2.1
  have hp2 := compareP h.cp (by unfold p2; fun_prop) h.dp dp2 (by norm_num [p2,h.p0]) hk1
  have hk2 := compareK h.ck (by unfold k2; fun_prop) h.weighted dk2 (by norm_num [k2,h.k0]) hp2
  have hp3 := compareP (by unfold p3; fun_prop) h.cp dp3 h.dp (by norm_num [p3,h.p0]) hk2
  have hk3 := compareK (by unfold k3; fun_prop) h.ck dk3 h.weighted (by norm_num [k3,h.k0]) hp3
  have hp4 := compareP h.cp (by unfold p4; fun_prop) h.dp dp4 (by norm_num [p4,h.p0]) hk3
  have hk4 := compareK h.ck (by unfold k4; fun_prop) h.weighted dk4 (by norm_num [k4,h.k0]) hp4
  have hp5 := compareP (by unfold p5; fun_prop) h.cp dp5 h.dp (by norm_num [p5,h.p0]) hk4
  have hk5 := compareK (by unfold k5; fun_prop) h.ck dk5 h.weighted (by norm_num [k5,h.k0]) hp5
  have hp6 := compareP h.cp (by unfold p6; fun_prop) h.dp dp6 (by norm_num [p6,h.p0]) hk5
  have hk6 := compareK h.ck (by unfold k6; fun_prop) h.weighted dk6 (by norm_num [k6,h.k0]) hp6
  have hp7 := compareP (by unfold p7; fun_prop) h.cp dp7 h.dp (by norm_num [p7,h.p0]) hk6
  exact ⟨hk5,hk6,hp7,hp6⟩

theorem Bessel.near (h : Bessel P K) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 5) :
    0 ≤ K x := by
  apply le_trans _ (h.bracket.1 x hx)
  let u := 25-x^2
  have hu' : 0 ≤ u := by unfold u; nlinarith
  have eq : k5 x = u^5/2477260800 + u^4/165150720 + 569*u^3/247726080 +
      3343*u^2/49545216 + 51839*u/33030144 + 138379/99090432 := by
    unfold u k5
    ring
  rw [eq]
  positivity

theorem Bessel.at_five (h : Bessel P K) :
    -66/1000 ≤ P 5 ∧ P 5 ≤ 0 ∧ 0 ≤ K 5 ∧ K 5 ≤ 2/1000 := by
  obtain ⟨_,b,c,d⟩ := h.bracket
  exact ⟨le_trans (by norm_num [p7]) (c 5 (by norm_num)),
    le_trans (d 5 (by norm_num)) (by norm_num [p6]),
    h.near (by norm_num) le_rfl,le_trans (b 5 (by norm_num)) (by norm_num [k6])⟩

end BLTP
#print axioms BLTP.Bessel.bracket
#print axioms BLTP.Bessel.near
#print axioms BLTP.Bessel.at_five
