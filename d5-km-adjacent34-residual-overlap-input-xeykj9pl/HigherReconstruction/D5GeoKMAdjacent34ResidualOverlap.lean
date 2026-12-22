import D5GeoKMAdjacent23ResidualOverlap

/-! The next literal pivot of the original K–M residual product.
The exact fourth original pivot and its local comparison with A₃. No global gluing. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
open scoped BigOperators
universe u

/-- Substitution from A₃ into A₂: p₂ ↦ ℓ₂p₃, q₂ ↦ p₃⁻¹.
The last equality is the coefficient of the genuine x-relator, not a
cancellation of the possibly vanishing prefix. -/
theorem adjacent34_forward_relations {B : Type u} [CommRing B]
    (p pi q l h t m x y : B)
    (hu : p * pi = 1) (hpq : p * q = h)
    (hy : y = q * t) (hx : x + (m * l) * p = 0) :
    (l * p) * pi - l = 0 ∧
      y - pi * (h * t) = 0 ∧
      x + m * (l * p) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, hu, mul_one, sub_self]
  · rw [hy, ← hpq]
    have he : pi * (p * q * t) = q * t := by
      calc
        _ = (p * pi) * (q * t) := by ring
        _ = _ := by rw [hu, one_mul]
    rw [he, sub_self]
  · simpa only [mul_assoc] using hx

/-- Substitution from A₂ into A₃: p₃ ↦ q₂⁻¹, q₃ ↦ ℓ₃q₂. -/
theorem adjacent34_inverse_relations {B : Type u} [CommRing B]
    (p q qi l h t m x y : B)
    (hu : q * qi = 1) (hpq : p * q = l)
    (hy : y = q * (h * t)) (hx : x + m * p = 0) :
    qi * (h * q) - h = 0 ∧
      y - (h * q) * t = 0 ∧
      x + (m * l) * qi = 0 := by
  have hpi : l * qi = p := by rw [← hpq, mul_assoc, hu, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · have he : qi * (h * q) = h := by
      calc
        _ = h * (q * qi) := by ring
        _ = _ := by rw [hu, mul_one]
    rw [he, sub_self]
  · rw [hy]
    ring
  · simpa only [mul_assoc, hpi] using hx

private abbrev fourthAddMulZero {B : Type u} [CommRing B] (x m p : B) : Prop :=
  x + m * p = 0

private theorem fourth_map_x {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x m p : A) (h : fourthAddMulZero x m p) :
    fourthAddMulZero (f x) (f m) (f p) := by
  simpa only [fourthAddMulZero, f.map_add, f.map_mul, f.map_zero] using congrArg f h

private theorem fourth_map_xprefix {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x m l p : A) (h : fourthAddMulZero x (m * l) p) :
    fourthAddMulZero (f x) (f m * f l) (f p) := by
  simpa only [f.map_mul] using fourth_map_x f x (m * l) p h

private theorem fourth_multiply {B : Type u} [CommRing B]
    {x x' y y' : B} (hx : x = x') (hy : y = y') : x * y = x' * y' :=
  congrArg₂ (· * ·) hx hy

private theorem fourth_inverse_fixed {B : Type u} [CommRing B]
    (x xi y : B) (h : x * xi = 1) (hy : xi * y = 1) : y = x := by
  calc
    y = (x * xi) * y := by rw [h, one_mul]
    _ = x * (xi * y) := mul_assoc _ _ _
    _ = x := by rw [hy, mul_one]

private theorem fourth_quotient_fixed {B : Type u} [CommRing B]
    (x xi y l : B) (h : x * xi = 1) (hxy : x * y = l) : l * xi = y := by
  calc
    l * xi = (x * y) * xi := by rw [hxy]
    _ = y * (x * xi) := by ring
    _ = y := by rw [h, mul_one]

private theorem fourth_explicit_inv_product {B : Type u} [CommRing B]
    (a ai b bi : B) (ha : a * ai = 1) (hb : b * bi = 1) :
    (a * b) * (ai * bi) = 1 := by
  calc
    _ = (a * ai) * (b * bi) := by ring
    _ = _ := by rw [ha, hb, one_mul]

private def fourth_reverseHom {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) : B →+* A := e.symm.toRingHom

private theorem fourth_reverse_read {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (g : B → A) (hg : Function.RightInverse g e) (b : B) :
    fourth_reverseHom e b = g b := by
  apply e.injective
  change e (e.symm b) = e (g b)
  exact (e.apply_symm_apply b).trans (hg b).symm

section Actual
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def fourthTail : VChart c i := headFactor c i 4

theorem adjacent34_tail_exact :
    thirdTail c i = headFactor c i 3 * fourthTail c i := by
  have h3 : (0 : Fin 2).succ.succ.succ = (3 : Fin 5) := by decide
  have h4 : (1 : Fin 2).succ.succ.succ = (4 : Fin 5) := by decide
  unfold thirdTail fourthTail
  rw [Fin.prod_univ_two, h3, h4]

/-- Exactly the fourth original pivot, with variables false=p₄ and true=q₄. -/
def fourthPivotIdeal : Ideal (MvPolynomial Bool (VChart c i)) :=
  Ideal.span ({MvPolynomial.X false * MvPolynomial.X true - MvPolynomial.C (headFactor c i 3),
    MvPolynomial.C (headYPrime c i) - MvPolynomial.X true * MvPolynomial.C (fourthTail c i),
    MvPolynomial.C (headXPrime c i) +
      MvPolynomial.C ((((2 * headFactor c i 0) * headFactor c i 1)) * headFactor c i 2) * MvPolynomial.X false} :
    Set (MvPolynomial Bool (VChart c i)))

abbrev FourthPivot := MvPolynomial Bool (VChart c i) ⧸ fourthPivotIdeal c i

def fourthPivotMk : MvPolynomial Bool (VChart c i) →+* FourthPivot c i :=
  Ideal.Quotient.mk (fourthPivotIdeal c i)

def fourthPivotScalar : VChart c i →+* FourthPivot c i :=
  (fourthPivotMk c i).comp MvPolynomial.C

def fourthPivotP : FourthPivot c i := fourthPivotMk c i (MvPolynomial.X false)

def fourthPivotQ : FourthPivot c i := fourthPivotMk c i (MvPolynomial.X true)

/-- The actual q₃-chart open in A₃; it is not the P_v-unit open. -/
abbrev ThirdNextOpen := Localization.Away (thirdPivotQ c i)

/-- The actual p₄-chart open in A₄. -/
abbrev FourthPreviousOpen := Localization.Away (fourthPivotP c i)


private theorem two34_mul :
    thirdPivotP c i * thirdPivotQ c i = thirdPivotScalar c i (headFactor c i 2) := by
  apply sub_eq_zero.mp
  change thirdPivotMk c i (MvPolynomial.X false) * thirdPivotMk c i (MvPolynomial.X true) -
    thirdPivotMk c i (MvPolynomial.C (headFactor c i 2)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem two34_y :
    thirdPivotScalar c i (headYPrime c i) = thirdPivotQ c i * thirdPivotScalar c i (thirdTail c i) := by
  apply sub_eq_zero.mp
  change thirdPivotMk c i (MvPolynomial.C (headYPrime c i)) -
    thirdPivotMk c i (MvPolynomial.X true) * thirdPivotMk c i (MvPolynomial.C (thirdTail c i)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem two34_x :
    fourthAddMulZero (thirdPivotScalar c i (headXPrime c i)) (thirdPivotScalar c i (((2 * headFactor c i 0) * headFactor c i 1)))
      (thirdPivotP c i) := by
  change thirdPivotMk c i (MvPolynomial.C (headXPrime c i)) +
    thirdPivotMk c i (MvPolynomial.C (((2 * headFactor c i 0) * headFactor c i 1))) * thirdPivotMk c i (MvPolynomial.X false) = 0
  rw [← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

def two34Open : ThirdPivot c i →+* ThirdNextOpen c i := algebraMap _ _

def two34Coeff : VChart c i →+* ThirdNextOpen c i :=
  (two34Open c i).comp (thirdPivotScalar c i)

def two34Inv : ThirdNextOpen c i :=
  IsLocalization.Away.invSelf (S := ThirdNextOpen c i) (thirdPivotQ c i)

private theorem two34_away_unit :
    two34Open c i (thirdPivotQ c i) * two34Inv c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := ThirdNextOpen c i) (thirdPivotQ c i)

private theorem two34_away_mul :
    two34Open c i (thirdPivotP c i) * two34Open c i (thirdPivotQ c i) =
      two34Coeff c i (headFactor c i 2) := by
  have h := congrArg (two34Open c i) (two34_mul c i)
  rw [(two34Open c i).map_mul] at h
  exact h

private theorem two34_away_y :
    two34Coeff c i (headYPrime c i) = two34Open c i (thirdPivotQ c i) *
      two34Coeff c i (thirdTail c i) := by
  have h := congrArg (two34Open c i) (two34_y c i)
  rw [(two34Open c i).map_mul] at h
  exact h

private theorem three34_mul :
    fourthPivotP c i * fourthPivotQ c i = fourthPivotScalar c i (headFactor c i 3) := by
  apply sub_eq_zero.mp
  change fourthPivotMk c i (MvPolynomial.X false) * fourthPivotMk c i (MvPolynomial.X true) -
    fourthPivotMk c i (MvPolynomial.C (headFactor c i 3)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem three34_y :
    fourthPivotScalar c i (headYPrime c i) = fourthPivotQ c i * fourthPivotScalar c i (fourthTail c i) := by
  apply sub_eq_zero.mp
  change fourthPivotMk c i (MvPolynomial.C (headYPrime c i)) -
    fourthPivotMk c i (MvPolynomial.X true) * fourthPivotMk c i (MvPolynomial.C (fourthTail c i)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem three34_x :
    fourthAddMulZero (fourthPivotScalar c i (headXPrime c i)) (fourthPivotScalar c i ((((2 * headFactor c i 0) * headFactor c i 1)) * headFactor c i 2))
      (fourthPivotP c i) := by
  change fourthPivotMk c i (MvPolynomial.C (headXPrime c i)) +
    fourthPivotMk c i (MvPolynomial.C ((((2 * headFactor c i 0) * headFactor c i 1)) * headFactor c i 2)) * fourthPivotMk c i (MvPolynomial.X false) = 0
  rw [← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

def three34Open : FourthPivot c i →+* FourthPreviousOpen c i := algebraMap _ _

def three34Coeff : VChart c i →+* FourthPreviousOpen c i :=
  (three34Open c i).comp (fourthPivotScalar c i)

def three34Inv : FourthPreviousOpen c i :=
  IsLocalization.Away.invSelf (S := FourthPreviousOpen c i) (fourthPivotP c i)

private theorem three34_away_unit :
    three34Open c i (fourthPivotP c i) * three34Inv c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := FourthPreviousOpen c i) (fourthPivotP c i)

private theorem three34_away_mul :
    three34Open c i (fourthPivotP c i) * three34Open c i (fourthPivotQ c i) =
      three34Coeff c i (headFactor c i 3) := by
  have h := congrArg (three34Open c i) (three34_mul c i)
  rw [(three34Open c i).map_mul] at h
  exact h

private theorem three34_away_y :
    three34Coeff c i (headYPrime c i) = three34Open c i (fourthPivotQ c i) *
      three34Coeff c i (fourthTail c i) := by
  have h := congrArg (three34Open c i) (three34_y c i)
  rw [(three34Open c i).map_mul] at h
  exact h

private theorem two34_away_x :
    fourthAddMulZero (two34Coeff c i (headXPrime c i))
      (two34Coeff c i (((2 * headFactor c i 0) * headFactor c i 1))) (two34Open c i (thirdPivotP c i)) :=
  fourth_map_x (two34Open c i) (thirdPivotScalar c i (headXPrime c i))
    (thirdPivotScalar c i (((2 * headFactor c i 0) * headFactor c i 1))) (thirdPivotP c i) (two34_x c i)

private theorem three34_away_x :
    fourthAddMulZero (three34Coeff c i (headXPrime c i))
      (three34Coeff c i (((2 * headFactor c i 0) * headFactor c i 1)) * three34Coeff c i (headFactor c i 2))
      (three34Open c i (fourthPivotP c i)) := by
  have h := fourth_map_x (three34Open c i) (fourthPivotScalar c i (headXPrime c i))
    (fourthPivotScalar c i ((((2 * headFactor c i 0) * headFactor c i 1)) * headFactor c i 2)) (fourthPivotP c i)
    (three34_x c i)
  change fourthAddMulZero (three34Coeff c i (headXPrime c i))
    (three34Coeff c i ((((2 * headFactor c i 0) * headFactor c i 1)) * headFactor c i 2))
    (three34Open c i (fourthPivotP c i)) at h
  rw [(three34Coeff c i).map_mul] at h
  exact h

private theorem two34_tail_map :
    two34Coeff c i (thirdTail c i) =
      two34Coeff c i (headFactor c i 3) * two34Coeff c i (fourthTail c i) := by
  rw [adjacent34_tail_exact, (two34Coeff c i).map_mul]

private theorem three34_tail_map :
    three34Coeff c i (thirdTail c i) =
      three34Coeff c i (headFactor c i 3) * three34Coeff c i (fourthTail c i) := by
  rw [adjacent34_tail_exact, (three34Coeff c i).map_mul]

private def fw34Values : Bool → FourthPreviousOpen c i
  | false => three34Coeff c i (headFactor c i 2) * three34Open c i (fourthPivotP c i)
  | true => three34Inv c i

private def fw34Eval : MvPolynomial Bool (VChart c i) →+* FourthPreviousOpen c i :=
  MvPolynomial.eval₂Hom (three34Coeff c i) (fw34Values c i)

private theorem fw34Eval_C (a : VChart c i) :
    fw34Eval c i (MvPolynomial.C a) = three34Coeff c i a := by
  simp only [fw34Eval, MvPolynomial.eval₂Hom_C]

private theorem fw34Eval_P :
    fw34Eval c i (MvPolynomial.X false) = three34Coeff c i (headFactor c i 2) * three34Open c i (fourthPivotP c i) := by
  simp only [fw34Eval, MvPolynomial.eval₂Hom_X', fw34Values]

private theorem fw34Eval_Q :
    fw34Eval c i (MvPolynomial.X true) = three34Inv c i := by
  simp only [fw34Eval, MvPolynomial.eval₂Hom_X', fw34Values]

private theorem fw34Eval_kills : thirdPivotIdeal c i ≤ RingHom.ker (fw34Eval c i) := by
  have h := adjacent34_forward_relations (three34Open c i (fourthPivotP c i))
    (three34Inv c i) (three34Open c i (fourthPivotQ c i))
    (three34Coeff c i (headFactor c i 2)) (three34Coeff c i (headFactor c i 3))
    (three34Coeff c i (fourthTail c i)) (three34Coeff c i (((2 * headFactor c i 0) * headFactor c i 1)))
    (three34Coeff c i (headXPrime c i)) (three34Coeff c i (headYPrime c i))
    (three34_away_unit c i) (three34_away_mul c i) (three34_away_y c i) (three34_away_x c i)
  apply Ideal.span_le.mpr
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · apply RingHom.mem_ker.mpr
    rw [(fw34Eval c i).map_sub, (fw34Eval c i).map_mul, fw34Eval_P c i, fw34Eval_Q c i,
      fw34Eval_C c i (headFactor c i 2)]
    exact h.1
  · apply RingHom.mem_ker.mpr
    rw [(fw34Eval c i).map_sub, (fw34Eval c i).map_mul, fw34Eval_C c i (headYPrime c i),
      fw34Eval_Q c i, fw34Eval_C c i (thirdTail c i), three34_tail_map c i]
    exact h.2.1
  · apply RingHom.mem_ker.mpr
    rw [(fw34Eval c i).map_add, (fw34Eval c i).map_mul, fw34Eval_C c i (headXPrime c i),
      fw34Eval_C c i (((2 * headFactor c i 0) * headFactor c i 1)), fw34Eval_P c i]
    exact h.2.2

private def fw34Map : ThirdPivot c i →+* FourthPreviousOpen c i :=
  Ideal.Quotient.lift (thirdPivotIdeal c i) (fw34Eval c i)
    (fun _ h => RingHom.mem_ker.mp (fw34Eval_kills c i h))

private theorem fw34Map_scalar (a : VChart c i) :
    fw34Map c i (thirdPivotScalar c i a) = three34Coeff c i a := by
  simpa only [fw34Map, thirdPivotScalar, RingHom.comp_apply, thirdPivotMk, Ideal.Quotient.lift_mk] using
    fw34Eval_C c i a

private theorem fw34Map_p : fw34Map c i (thirdPivotP c i) = three34Coeff c i (headFactor c i 2) * three34Open c i (fourthPivotP c i) := by
  simpa only [fw34Map, thirdPivotP, thirdPivotMk, Ideal.Quotient.lift_mk] using fw34Eval_P c i

private theorem fw34Map_q : fw34Map c i (thirdPivotQ c i) = three34Inv c i := by
  simpa only [fw34Map, thirdPivotQ, thirdPivotMk, Ideal.Quotient.lift_mk] using fw34Eval_Q c i

private def bw34Values : Bool → ThirdNextOpen c i
  | false => two34Inv c i
  | true => two34Coeff c i (headFactor c i 3) * two34Open c i (thirdPivotQ c i)

private def bw34Eval : MvPolynomial Bool (VChart c i) →+* ThirdNextOpen c i :=
  MvPolynomial.eval₂Hom (two34Coeff c i) (bw34Values c i)

private theorem bw34Eval_C (a : VChart c i) :
    bw34Eval c i (MvPolynomial.C a) = two34Coeff c i a := by
  simp only [bw34Eval, MvPolynomial.eval₂Hom_C]

private theorem bw34Eval_P :
    bw34Eval c i (MvPolynomial.X false) = two34Inv c i := by
  simp only [bw34Eval, MvPolynomial.eval₂Hom_X', bw34Values]

private theorem bw34Eval_Q :
    bw34Eval c i (MvPolynomial.X true) = two34Coeff c i (headFactor c i 3) * two34Open c i (thirdPivotQ c i) := by
  simp only [bw34Eval, MvPolynomial.eval₂Hom_X', bw34Values]

private theorem bw34Eval_kills : fourthPivotIdeal c i ≤ RingHom.ker (bw34Eval c i) := by
  have hy := (two34_away_y c i).trans
    (congrArg (fun x => two34Open c i (thirdPivotQ c i) * x) (two34_tail_map c i))
  have h := adjacent34_inverse_relations (two34Open c i (thirdPivotP c i))
    (two34Open c i (thirdPivotQ c i)) (two34Inv c i)
    (two34Coeff c i (headFactor c i 2)) (two34Coeff c i (headFactor c i 3))
    (two34Coeff c i (fourthTail c i)) (two34Coeff c i (((2 * headFactor c i 0) * headFactor c i 1)))
    (two34Coeff c i (headXPrime c i)) (two34Coeff c i (headYPrime c i))
    (two34_away_unit c i) (two34_away_mul c i) hy (two34_away_x c i)
  apply Ideal.span_le.mpr
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · apply RingHom.mem_ker.mpr
    rw [(bw34Eval c i).map_sub, (bw34Eval c i).map_mul, bw34Eval_P c i, bw34Eval_Q c i,
      bw34Eval_C c i (headFactor c i 3)]
    exact h.1
  · apply RingHom.mem_ker.mpr
    rw [(bw34Eval c i).map_sub, (bw34Eval c i).map_mul, bw34Eval_C c i (headYPrime c i),
      bw34Eval_Q c i, bw34Eval_C c i (fourthTail c i)]
    exact h.2.1
  · apply RingHom.mem_ker.mpr
    rw [(bw34Eval c i).map_add, (bw34Eval c i).map_mul, bw34Eval_C c i (headXPrime c i),
      bw34Eval_C c i ((((2 * headFactor c i 0) * headFactor c i 1)) * headFactor c i 2), bw34Eval_P c i, (two34Coeff c i).map_mul]
    exact h.2.2

private def bw34Map : FourthPivot c i →+* ThirdNextOpen c i :=
  Ideal.Quotient.lift (fourthPivotIdeal c i) (bw34Eval c i)
    (fun _ h => RingHom.mem_ker.mp (bw34Eval_kills c i h))

private theorem bw34Map_scalar (a : VChart c i) :
    bw34Map c i (fourthPivotScalar c i a) = two34Coeff c i a := by
  simpa only [bw34Map, fourthPivotScalar, RingHom.comp_apply, fourthPivotMk, Ideal.Quotient.lift_mk] using
    bw34Eval_C c i a

private theorem bw34Map_p : bw34Map c i (fourthPivotP c i) = two34Inv c i := by
  simpa only [bw34Map, fourthPivotP, fourthPivotMk, Ideal.Quotient.lift_mk] using bw34Eval_P c i

private theorem bw34Map_q : bw34Map c i (fourthPivotQ c i) = two34Coeff c i (headFactor c i 3) * two34Open c i (thirdPivotQ c i) := by
  simpa only [bw34Map, fourthPivotQ, fourthPivotMk, Ideal.Quotient.lift_mk] using bw34Eval_Q c i

private theorem fw34Map_unit : IsUnit (fw34Map c i (thirdPivotQ c i)) := by
  rw [fw34Map_q]
  exact isUnit_of_mul_eq_one _ _
    ((mul_comm (three34Inv c i) (three34Open c i (fourthPivotP c i))).trans
      (three34_away_unit c i))

private theorem bw34Map_unit : IsUnit (bw34Map c i (fourthPivotP c i)) := by
  rw [bw34Map_p]
  exact isUnit_of_mul_eq_one _ _
    ((mul_comm (two34Inv c i) (two34Open c i (thirdPivotQ c i))).trans (two34_away_unit c i))

def adjacent34ForwardHom : ThirdNextOpen c i →+* FourthPreviousOpen c i :=
  IsLocalization.Away.lift (S := ThirdNextOpen c i) (g := fw34Map c i)
    (thirdPivotQ c i) (fw34Map_unit c i)

def adjacent34ReverseHom : FourthPreviousOpen c i →+* ThirdNextOpen c i :=
  IsLocalization.Away.lift (S := FourthPreviousOpen c i) (g := bw34Map c i)
    (fourthPivotP c i) (bw34Map_unit c i)

private theorem fw34Loc_scalar (a : VChart c i) :
    adjacent34ForwardHom c i (two34Coeff c i a) = three34Coeff c i a :=
  (IsLocalization.Away.lift_eq (S := ThirdNextOpen c i) (g := fw34Map c i)
    (thirdPivotQ c i) (fw34Map_unit c i) (thirdPivotScalar c i a)).trans (fw34Map_scalar c i a)

private theorem bw34Loc_scalar (a : VChart c i) :
    adjacent34ReverseHom c i (three34Coeff c i a) = two34Coeff c i a :=
  (IsLocalization.Away.lift_eq (S := FourthPreviousOpen c i) (g := bw34Map c i)
    (fourthPivotP c i) (bw34Map_unit c i) (fourthPivotScalar c i a)).trans (bw34Map_scalar c i a)

private theorem fw34Loc_p :
    adjacent34ForwardHom c i (two34Open c i (thirdPivotP c i)) =
      three34Coeff c i (headFactor c i 2) * three34Open c i (fourthPivotP c i) :=
  (IsLocalization.Away.lift_eq (S := ThirdNextOpen c i) (g := fw34Map c i)
    (thirdPivotQ c i) (fw34Map_unit c i) (thirdPivotP c i)).trans (fw34Map_p c i)

private theorem fw34Loc_q :
    adjacent34ForwardHom c i (two34Open c i (thirdPivotQ c i)) = three34Inv c i :=
  (IsLocalization.Away.lift_eq (S := ThirdNextOpen c i) (g := fw34Map c i)
    (thirdPivotQ c i) (fw34Map_unit c i) (thirdPivotQ c i)).trans (fw34Map_q c i)

private theorem bw34Loc_p :
    adjacent34ReverseHom c i (three34Open c i (fourthPivotP c i)) = two34Inv c i :=
  (IsLocalization.Away.lift_eq (S := FourthPreviousOpen c i) (g := bw34Map c i)
    (fourthPivotP c i) (bw34Map_unit c i) (fourthPivotP c i)).trans (bw34Map_p c i)

private theorem bw34Loc_q :
    adjacent34ReverseHom c i (three34Open c i (fourthPivotQ c i)) =
      two34Coeff c i (headFactor c i 3) * two34Open c i (thirdPivotQ c i) :=
  (IsLocalization.Away.lift_eq (S := FourthPreviousOpen c i) (g := bw34Map c i)
    (fourthPivotP c i) (bw34Map_unit c i) (fourthPivotQ c i)).trans (bw34Map_q c i)

private theorem bw34Loc_inv : adjacent34ReverseHom c i (three34Inv c i) =
    two34Open c i (thirdPivotQ c i) := by
  have h := congrArg (adjacent34ReverseHom c i) (three34_away_unit c i)
  rw [(adjacent34ReverseHom c i).map_mul, bw34Loc_p c i, (adjacent34ReverseHom c i).map_one] at h
  exact fourth_inverse_fixed (two34Open c i (thirdPivotQ c i)) (two34Inv c i)
    (adjacent34ReverseHom c i (three34Inv c i)) (two34_away_unit c i) h

private theorem fw34Loc_inv : adjacent34ForwardHom c i (two34Inv c i) =
    three34Open c i (fourthPivotP c i) := by
  have h := congrArg (adjacent34ForwardHom c i) (two34_away_unit c i)
  rw [(adjacent34ForwardHom c i).map_mul, fw34Loc_q c i, (adjacent34ForwardHom c i).map_one] at h
  exact fourth_inverse_fixed (three34Open c i (fourthPivotP c i)) (three34Inv c i)
    (adjacent34ForwardHom c i (two34Inv c i)) (three34_away_unit c i) h

private theorem bwfw34_id :
    (adjacent34ReverseHom c i).comp (adjacent34ForwardHom c i) =
      RingHom.id (ThirdNextOpen c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (thirdPivotQ c i))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change adjacent34ReverseHom c i (adjacent34ForwardHom c i (two34Coeff c i a)) =
      two34Coeff c i a
    exact (congrArg (adjacent34ReverseHom c i) (fw34Loc_scalar c i a)).trans (bw34Loc_scalar c i a)
  · intro j
    cases j
    · change adjacent34ReverseHom c i
        (adjacent34ForwardHom c i (two34Open c i (thirdPivotP c i))) = two34Open c i (thirdPivotP c i)
      calc
        _ = two34Coeff c i (headFactor c i 2) * two34Inv c i :=
          (congrArg (adjacent34ReverseHom c i) (fw34Loc_p c i)).trans
            (((adjacent34ReverseHom c i).map_mul _ _).trans
              (fourth_multiply (bw34Loc_scalar c i (headFactor c i 2)) (bw34Loc_p c i)))
        _ = _ := fourth_quotient_fixed _ _ _ _ (two34_away_unit c i)
          ((mul_comm _ _).trans (two34_away_mul c i))
    · change adjacent34ReverseHom c i
        (adjacent34ForwardHom c i (two34Open c i (thirdPivotQ c i))) = two34Open c i (thirdPivotQ c i)
      exact (congrArg (adjacent34ReverseHom c i) (fw34Loc_q c i)).trans (bw34Loc_inv c i)

private theorem fwbw34_id :
    (adjacent34ForwardHom c i).comp (adjacent34ReverseHom c i) =
      RingHom.id (FourthPreviousOpen c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (fourthPivotP c i))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change adjacent34ForwardHom c i (adjacent34ReverseHom c i (three34Coeff c i a)) =
      three34Coeff c i a
    exact (congrArg (adjacent34ForwardHom c i) (bw34Loc_scalar c i a)).trans (fw34Loc_scalar c i a)
  · intro j
    cases j
    · change adjacent34ForwardHom c i
        (adjacent34ReverseHom c i (three34Open c i (fourthPivotP c i))) = three34Open c i (fourthPivotP c i)
      exact (congrArg (adjacent34ForwardHom c i) (bw34Loc_p c i)).trans (fw34Loc_inv c i)
    · change adjacent34ForwardHom c i
        (adjacent34ReverseHom c i (three34Open c i (fourthPivotQ c i))) = three34Open c i (fourthPivotQ c i)
      calc
        _ = three34Coeff c i (headFactor c i 3) * three34Inv c i :=
          (congrArg (adjacent34ForwardHom c i) (bw34Loc_q c i)).trans
            (((adjacent34ForwardHom c i).map_mul _ _).trans
              (fourth_multiply (fw34Loc_scalar c i (headFactor c i 3)) (fw34Loc_q c i)))
        _ = _ := fourth_quotient_fixed _ _ _ _ (three34_away_unit c i) (three34_away_mul c i)

/-- A₃ and A₄ agree on their actual adjacent ratio opens, not only on D(P_v). -/
def actual_adjacent34_overlap :=
  RingEquiv.ofRingHom (adjacent34ForwardHom c i) (adjacent34ReverseHom c i)
    (fwbw34_id c i) (bwfw34_id c i)

theorem actual_adjacent34_overlap_inverse_exact :
    Function.LeftInverse (adjacent34ReverseHom c i)
        (fun a : ThirdNextOpen c i => actual_adjacent34_overlap c i a) ∧
    Function.RightInverse (adjacent34ReverseHom c i)
        (fun a : ThirdNextOpen c i => actual_adjacent34_overlap c i a) := by
  constructor
  · intro a
    change adjacent34ReverseHom c i (adjacent34ForwardHom c i a) = a
    exact congrArg (fun F : ThirdNextOpen c i →+* ThirdNextOpen c i => F a) (bwfw34_id c i)
  · intro a
    change adjacent34ForwardHom c i (adjacent34ReverseHom c i a) = a
    exact congrArg (fun F : FourthPreviousOpen c i →+* FourthPreviousOpen c i => F a) (fwbw34_id c i)

theorem actual_adjacent34_scalars (a : VChart c i) :
    actual_adjacent34_overlap c i (two34Coeff c i a) = three34Coeff c i a ∧
      adjacent34ReverseHom c i (three34Coeff c i a) = two34Coeff c i a :=
  ⟨fw34Loc_scalar c i a, bw34Loc_scalar c i a⟩

theorem actual_adjacent34_coordinates :
    actual_adjacent34_overlap c i (two34Open c i (thirdPivotP c i)) =
        three34Coeff c i (headFactor c i 2) * three34Open c i (fourthPivotP c i) ∧
      actual_adjacent34_overlap c i (two34Open c i (thirdPivotQ c i)) = three34Inv c i ∧
      adjacent34ReverseHom c i (three34Open c i (fourthPivotP c i)) = two34Inv c i ∧
      adjacent34ReverseHom c i (three34Open c i (fourthPivotQ c i)) =
        two34Coeff c i (headFactor c i 3) * two34Open c i (thirdPivotQ c i) :=
  ⟨fw34Loc_p c i, fw34Loc_q c i, bw34Loc_p c i, bw34Loc_q c i⟩


end Actual

def pivotGapIndices (r s : Fin 5) : Finset (Fin 5) :=
  Finset.univ.filter (fun j => r < j ∧ j < s)

def pivotGapProduct {R : Type u} [CommRing R] (l : Fin 5 → R) (r s : Fin 5) : R :=
  (pivotGapIndices r s).prod l

theorem pivot_gap_split {R : Type u} [CommRing R] (l : Fin 5 → R)
    {r s t : Fin 5} (hrs : r < s) (hst : s < t) :
    pivotGapProduct l r t = pivotGapProduct l r s * l s * pivotGapProduct l s t := by
  classical
  have hsplit : pivotGapIndices r t =
      (pivotGapIndices r s ∪ {s}) ∪ pivotGapIndices s t := by
    ext j
    simp only [pivotGapIndices, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_singleton]
    constructor
    · intro h
      rcases lt_trichotomy j s with hjs | hjs | hsj
      · exact Or.inl (Or.inl ⟨h.1, hjs⟩)
      · exact Or.inl (Or.inr hjs)
      · exact Or.inr ⟨hsj, h.2⟩
    · rintro ((h | rfl) | h)
      · exact ⟨h.1, h.2.trans hst⟩
      · exact ⟨hrs, hst⟩
      · exact ⟨hrs.trans h.1, h.2⟩
  have d1 : Disjoint (pivotGapIndices r s) ({s} : Finset (Fin 5)) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hS
    have e : j = s := Finset.mem_singleton.mp hS
    have q : j < s := (Finset.mem_filter.mp hj).2.2
    exact lt_irrefl s (e ▸ q)
  have d2 : Disjoint (pivotGapIndices r s ∪ {s}) (pivotGapIndices s t) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hL hR
    have hsj : s < j := (Finset.mem_filter.mp hR).2.1
    rcases Finset.mem_union.mp hL with hL | hL
    · exact (not_lt_of_ge hsj.le) (Finset.mem_filter.mp hL).2.2
    · have e : j = s := Finset.mem_singleton.mp hL
      exact lt_irrefl s (e ▸ hsj)
  unfold pivotGapProduct
  rw [hsplit, Finset.prod_union d2, Finset.prod_union d1, Finset.prod_singleton]

section Actual
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def actualPivotGap (r s : Fin 5) : VChart c i :=
  pivotGapProduct (headFactor c i) r s

theorem actual_pivot_first_triple_gap :
    actualPivotGap c i 0 2 = headFactor c i 1 := by
  have h : pivotGapIndices 0 2 = ({1} : Finset (Fin 5)) := by decide
  rw [actualPivotGap, pivotGapProduct, h, Finset.prod_singleton]

/-- In the original ratios, the path through pivot s and the direct
extreme-pivot route invert literally the same element. No inverse of P_v
or cancellation of a possibly vanishing factor is used. -/
theorem actual_pivot_extreme_denominator {B : Type u} [CommRing B]
    (f : VChart c i →+* B) (q : B) {r s t : Fin 5} (hrs : r < s) (hst : s < t) :
    q * f (actualPivotGap c i r t) =
      (q * f (actualPivotGap c i r s) * f (headFactor c i s)) * f (actualPivotGap c i s t) := by
  have hg : actualPivotGap c i r t =
      actualPivotGap c i r s * headFactor c i s * actualPivotGap c i s t :=
    pivot_gap_split (headFactor c i) hrs hst
  rw [hg, f.map_mul, f.map_mul]
  ring

/-- Once localized in the original extreme chart, the two expressions for
p_t and q_t are equal by the actual factor identity and uniqueness of inverse.
This is the generator arithmetic before assembling all chart maps. -/
theorem actual_pivot_extreme_coordinate_values {B : Type u} [CommRing B]
    (f : VChart c i →+* B) (q pPath pDirect : B)
    {r s t : Fin 5} (hrs : r < s) (hst : s < t)
    (hPath : ((q * f (actualPivotGap c i r s) * f (headFactor c i s)) *
        f (actualPivotGap c i s t)) * pPath = 1)
    (hDirect : (q * f (actualPivotGap c i r t)) * pDirect = 1) :
    pPath = pDirect ∧
      ((q * f (actualPivotGap c i r s) * f (headFactor c i s)) *
          f (actualPivotGap c i s t)) * f (headFactor c i t) =
        (q * f (actualPivotGap c i r t)) * f (headFactor c i t) := by
  have he := actual_pivot_extreme_denominator c i f q hrs hst
  have h1 : (q * f (actualPivotGap c i r t)) * pPath = 1 := by
    rw [he]
    exact hPath
  refine ⟨?_, ?_⟩
  · calc
      pPath = pPath * ((q * f (actualPivotGap c i r t)) * pDirect) := by rw [hDirect, mul_one]
      _ = ((q * f (actualPivotGap c i r t)) * pPath) * pDirect := by ring
      _ = pDirect := by rw [h1, one_mul]
  · rw [he]

end Actual

#print axioms pivot_gap_split
#print axioms actual_pivot_extreme_denominator
#print axioms actual_pivot_extreme_coordinate_values
#print axioms adjacent34_tail_exact
#print axioms actual_adjacent34_overlap
#print axioms actual_adjacent34_overlap_inverse_exact
#print axioms actual_adjacent34_scalars
#print axioms actual_adjacent34_coordinates

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
