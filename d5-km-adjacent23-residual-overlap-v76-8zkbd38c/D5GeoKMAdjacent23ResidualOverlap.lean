import D5GeoKMAdjacentResidualOverlap

/-! The next literal pivot of the original K–M residual product.
The checked D₅ A₂ is imported unchanged. Both localized arrows and the
coordinate cocycle on the first actual triple open are explicit. This does
not construct the glued scheme or assert an original bundle frame. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
open scoped BigOperators
universe u

/-- Substitution from A₃ into A₂: p₂ ↦ ℓ₂p₃, q₂ ↦ p₃⁻¹.
The last equality is the coefficient of the genuine x-relator, not a
cancellation of the possibly vanishing prefix. -/
theorem adjacent23_forward_relations {B : Type u} [CommRing B]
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
theorem adjacent23_inverse_relations {B : Type u} [CommRing B]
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

private abbrev nextAddMulZero {B : Type u} [CommRing B] (x m p : B) : Prop :=
  x + m * p = 0

private theorem next_map_x {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x m p : A) (h : nextAddMulZero x m p) :
    nextAddMulZero (f x) (f m) (f p) := by
  simpa only [nextAddMulZero, f.map_add, f.map_mul, f.map_zero] using congrArg f h

private theorem next_multiply {B : Type u} [CommRing B]
    {x x' y y' : B} (hx : x = x') (hy : y = y') : x * y = x' * y' :=
  congrArg₂ (· * ·) hx hy

private theorem next_inverse_fixed {B : Type u} [CommRing B]
    (x xi y : B) (h : x * xi = 1) (hy : xi * y = 1) : y = x := by
  calc
    y = (x * xi) * y := by rw [h, one_mul]
    _ = x * (xi * y) := mul_assoc _ _ _
    _ = x := by rw [hy, mul_one]

private theorem next_quotient_fixed {B : Type u} [CommRing B]
    (x xi y l : B) (h : x * xi = 1) (hxy : x * y = l) : l * xi = y := by
  calc
    l * xi = (x * y) * xi := by rw [hxy]
    _ = y * (x * xi) := by ring
    _ = y := by rw [h, mul_one]

private theorem next_explicit_inv_product {B : Type u} [CommRing B]
    (a ai b bi : B) (ha : a * ai = 1) (hb : b * bi = 1) :
    (a * b) * (ai * bi) = 1 := by
  calc
    _ = (a * ai) * (b * bi) := by ring
    _ = _ := by rw [ha, hb, one_mul]

private def next_reverseHom {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) : B →+* A := e.symm.toRingHom

private theorem next_reverse_read {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (g : B → A) (hg : Function.RightInverse g e) (b : B) :
    next_reverseHom e b = g b := by
  apply e.injective
  change e (e.symm b) = e (g b)
  exact (e.apply_symm_apply b).trans (hg b).symm

section Actual
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

/-- ℓ₄ℓ₅, using the very same ordered Cartan factors as the accepted A₂. -/
def thirdTail : VChart c i := ∏ j : Fin 2, headFactor c i j.succ.succ.succ

theorem adjacent23_tail_exact :
    nextTail c i = headFactor c i 2 * thirdTail c i := by
  unfold nextTail thirdTail
  exact Fin.prod_univ_succ (fun j : Fin 3 => headFactor c i j.succ.succ)

/-- Exactly the third original pivot, with variables false=p₃ and true=q₃. -/
def thirdPivotIdeal : Ideal (MvPolynomial Bool (VChart c i)) :=
  Ideal.span ({MvPolynomial.X false * MvPolynomial.X true - MvPolynomial.C (headFactor c i 2),
    MvPolynomial.C (headYPrime c i) - MvPolynomial.X true * MvPolynomial.C (thirdTail c i),
    MvPolynomial.C (headXPrime c i) +
      MvPolynomial.C ((2 * headFactor c i 0) * headFactor c i 1) * MvPolynomial.X false} :
    Set (MvPolynomial Bool (VChart c i)))

abbrev ThirdPivot := MvPolynomial Bool (VChart c i) ⧸ thirdPivotIdeal c i

def thirdPivotMk : MvPolynomial Bool (VChart c i) →+* ThirdPivot c i :=
  Ideal.Quotient.mk (thirdPivotIdeal c i)

def thirdPivotScalar : VChart c i →+* ThirdPivot c i :=
  (thirdPivotMk c i).comp MvPolynomial.C

def thirdPivotP : ThirdPivot c i := thirdPivotMk c i (MvPolynomial.X false)

def thirdPivotQ : ThirdPivot c i := thirdPivotMk c i (MvPolynomial.X true)

/-- The actual q₂-chart open in A₂; it is not the P_v-unit open. -/
abbrev SecondNextOpen := Localization.Away (adjacentQ c i)

/-- The actual p₃-chart open in A₃. -/
abbrev ThirdPreviousOpen := Localization.Away (thirdPivotP c i)


private theorem two23_mul :
    adjacentP c i * adjacentQ c i = adjacentScalar c i (headFactor c i 1) := by
  apply sub_eq_zero.mp
  change adjacentMk c i (MvPolynomial.X false) * adjacentMk c i (MvPolynomial.X true) -
    adjacentMk c i (MvPolynomial.C (headFactor c i 1)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem two23_y :
    adjacentScalar c i (headYPrime c i) = adjacentQ c i * adjacentScalar c i (nextTail c i) := by
  apply sub_eq_zero.mp
  change adjacentMk c i (MvPolynomial.C (headYPrime c i)) -
    adjacentMk c i (MvPolynomial.X true) * adjacentMk c i (MvPolynomial.C (nextTail c i)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem two23_x :
    nextAddMulZero (adjacentScalar c i (headXPrime c i)) (adjacentScalar c i (2 * headFactor c i 0))
      (adjacentP c i) := by
  change adjacentMk c i (MvPolynomial.C (headXPrime c i)) +
    adjacentMk c i (MvPolynomial.C (2 * headFactor c i 0)) * adjacentMk c i (MvPolynomial.X false) = 0
  rw [← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

def two23Open : Adjacent c i →+* SecondNextOpen c i := algebraMap _ _

def two23Coeff : VChart c i →+* SecondNextOpen c i :=
  (two23Open c i).comp (adjacentScalar c i)

def two23Inv : SecondNextOpen c i :=
  IsLocalization.Away.invSelf (S := SecondNextOpen c i) (adjacentQ c i)

private theorem two23_away_unit :
    two23Open c i (adjacentQ c i) * two23Inv c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := SecondNextOpen c i) (adjacentQ c i)

private theorem two23_away_mul :
    two23Open c i (adjacentP c i) * two23Open c i (adjacentQ c i) =
      two23Coeff c i (headFactor c i 1) := by
  have h := congrArg (two23Open c i) (two23_mul c i)
  rw [(two23Open c i).map_mul] at h
  exact h

private theorem two23_away_y :
    two23Coeff c i (headYPrime c i) = two23Open c i (adjacentQ c i) *
      two23Coeff c i (nextTail c i) := by
  have h := congrArg (two23Open c i) (two23_y c i)
  rw [(two23Open c i).map_mul] at h
  exact h

private theorem three23_mul :
    thirdPivotP c i * thirdPivotQ c i = thirdPivotScalar c i (headFactor c i 2) := by
  apply sub_eq_zero.mp
  change thirdPivotMk c i (MvPolynomial.X false) * thirdPivotMk c i (MvPolynomial.X true) -
    thirdPivotMk c i (MvPolynomial.C (headFactor c i 2)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem three23_y :
    thirdPivotScalar c i (headYPrime c i) = thirdPivotQ c i * thirdPivotScalar c i (thirdTail c i) := by
  apply sub_eq_zero.mp
  change thirdPivotMk c i (MvPolynomial.C (headYPrime c i)) -
    thirdPivotMk c i (MvPolynomial.X true) * thirdPivotMk c i (MvPolynomial.C (thirdTail c i)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem three23_x :
    nextAddMulZero (thirdPivotScalar c i (headXPrime c i)) (thirdPivotScalar c i ((2 * headFactor c i 0) * headFactor c i 1))
      (thirdPivotP c i) := by
  change thirdPivotMk c i (MvPolynomial.C (headXPrime c i)) +
    thirdPivotMk c i (MvPolynomial.C ((2 * headFactor c i 0) * headFactor c i 1)) * thirdPivotMk c i (MvPolynomial.X false) = 0
  rw [← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

def three23Open : ThirdPivot c i →+* ThirdPreviousOpen c i := algebraMap _ _

def three23Coeff : VChart c i →+* ThirdPreviousOpen c i :=
  (three23Open c i).comp (thirdPivotScalar c i)

def three23Inv : ThirdPreviousOpen c i :=
  IsLocalization.Away.invSelf (S := ThirdPreviousOpen c i) (thirdPivotP c i)

private theorem three23_away_unit :
    three23Open c i (thirdPivotP c i) * three23Inv c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := ThirdPreviousOpen c i) (thirdPivotP c i)

private theorem three23_away_mul :
    three23Open c i (thirdPivotP c i) * three23Open c i (thirdPivotQ c i) =
      three23Coeff c i (headFactor c i 2) := by
  have h := congrArg (three23Open c i) (three23_mul c i)
  rw [(three23Open c i).map_mul] at h
  exact h

private theorem three23_away_y :
    three23Coeff c i (headYPrime c i) = three23Open c i (thirdPivotQ c i) *
      three23Coeff c i (thirdTail c i) := by
  have h := congrArg (three23Open c i) (three23_y c i)
  rw [(three23Open c i).map_mul] at h
  exact h

private theorem two23_away_x :
    nextAddMulZero (two23Coeff c i (headXPrime c i))
      (two23Coeff c i (2 * headFactor c i 0)) (two23Open c i (adjacentP c i)) :=
  next_map_x (two23Open c i) (adjacentScalar c i (headXPrime c i))
    (adjacentScalar c i (2 * headFactor c i 0)) (adjacentP c i) (two23_x c i)

private theorem three23_away_x :
    nextAddMulZero (three23Coeff c i (headXPrime c i))
      (three23Coeff c i (2 * headFactor c i 0) * three23Coeff c i (headFactor c i 1))
      (three23Open c i (thirdPivotP c i)) := by
  have h := next_map_x (three23Open c i) (thirdPivotScalar c i (headXPrime c i))
    (thirdPivotScalar c i ((2 * headFactor c i 0) * headFactor c i 1)) (thirdPivotP c i)
    (three23_x c i)
  change nextAddMulZero (three23Coeff c i (headXPrime c i))
    (three23Coeff c i ((2 * headFactor c i 0) * headFactor c i 1))
    (three23Open c i (thirdPivotP c i)) at h
  rw [(three23Coeff c i).map_mul] at h
  exact h

private theorem two23_tail_map :
    two23Coeff c i (nextTail c i) =
      two23Coeff c i (headFactor c i 2) * two23Coeff c i (thirdTail c i) := by
  rw [adjacent23_tail_exact, (two23Coeff c i).map_mul]

private theorem three23_tail_map :
    three23Coeff c i (nextTail c i) =
      three23Coeff c i (headFactor c i 2) * three23Coeff c i (thirdTail c i) := by
  rw [adjacent23_tail_exact, (three23Coeff c i).map_mul]

private def fw23Values : Bool → ThirdPreviousOpen c i
  | false => three23Coeff c i (headFactor c i 1) * three23Open c i (thirdPivotP c i)
  | true => three23Inv c i

private def fw23Eval : MvPolynomial Bool (VChart c i) →+* ThirdPreviousOpen c i :=
  MvPolynomial.eval₂Hom (three23Coeff c i) (fw23Values c i)

private theorem fw23Eval_C (a : VChart c i) :
    fw23Eval c i (MvPolynomial.C a) = three23Coeff c i a := by
  simp only [fw23Eval, MvPolynomial.eval₂Hom_C]

private theorem fw23Eval_P :
    fw23Eval c i (MvPolynomial.X false) = three23Coeff c i (headFactor c i 1) * three23Open c i (thirdPivotP c i) := by
  simp only [fw23Eval, MvPolynomial.eval₂Hom_X', fw23Values]

private theorem fw23Eval_Q :
    fw23Eval c i (MvPolynomial.X true) = three23Inv c i := by
  simp only [fw23Eval, MvPolynomial.eval₂Hom_X', fw23Values]

private theorem fw23Eval_kills : adjacentIdeal c i ≤ RingHom.ker (fw23Eval c i) := by
  have h := adjacent23_forward_relations (three23Open c i (thirdPivotP c i))
    (three23Inv c i) (three23Open c i (thirdPivotQ c i))
    (three23Coeff c i (headFactor c i 1)) (three23Coeff c i (headFactor c i 2))
    (three23Coeff c i (thirdTail c i)) (three23Coeff c i (2 * headFactor c i 0))
    (three23Coeff c i (headXPrime c i)) (three23Coeff c i (headYPrime c i))
    (three23_away_unit c i) (three23_away_mul c i) (three23_away_y c i) (three23_away_x c i)
  apply Ideal.span_le.mpr
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · apply RingHom.mem_ker.mpr
    rw [(fw23Eval c i).map_sub, (fw23Eval c i).map_mul, fw23Eval_P c i, fw23Eval_Q c i,
      fw23Eval_C c i (headFactor c i 1)]
    exact h.1
  · apply RingHom.mem_ker.mpr
    rw [(fw23Eval c i).map_sub, (fw23Eval c i).map_mul, fw23Eval_C c i (headYPrime c i),
      fw23Eval_Q c i, fw23Eval_C c i (nextTail c i), three23_tail_map c i]
    exact h.2.1
  · apply RingHom.mem_ker.mpr
    rw [(fw23Eval c i).map_add, (fw23Eval c i).map_mul, fw23Eval_C c i (headXPrime c i),
      fw23Eval_C c i (2 * headFactor c i 0), fw23Eval_P c i]
    exact h.2.2

private def fw23Map : Adjacent c i →+* ThirdPreviousOpen c i :=
  Ideal.Quotient.lift (adjacentIdeal c i) (fw23Eval c i)
    (fun _ h => RingHom.mem_ker.mp (fw23Eval_kills c i h))

private theorem fw23Map_scalar (a : VChart c i) :
    fw23Map c i (adjacentScalar c i a) = three23Coeff c i a := by
  simpa only [fw23Map, adjacentScalar, RingHom.comp_apply, adjacentMk, Ideal.Quotient.lift_mk] using
    fw23Eval_C c i a

private theorem fw23Map_p : fw23Map c i (adjacentP c i) = three23Coeff c i (headFactor c i 1) * three23Open c i (thirdPivotP c i) := by
  simpa only [fw23Map, adjacentP, adjacentMk, Ideal.Quotient.lift_mk] using fw23Eval_P c i

private theorem fw23Map_q : fw23Map c i (adjacentQ c i) = three23Inv c i := by
  simpa only [fw23Map, adjacentQ, adjacentMk, Ideal.Quotient.lift_mk] using fw23Eval_Q c i

private def bw23Values : Bool → SecondNextOpen c i
  | false => two23Inv c i
  | true => two23Coeff c i (headFactor c i 2) * two23Open c i (adjacentQ c i)

private def bw23Eval : MvPolynomial Bool (VChart c i) →+* SecondNextOpen c i :=
  MvPolynomial.eval₂Hom (two23Coeff c i) (bw23Values c i)

private theorem bw23Eval_C (a : VChart c i) :
    bw23Eval c i (MvPolynomial.C a) = two23Coeff c i a := by
  simp only [bw23Eval, MvPolynomial.eval₂Hom_C]

private theorem bw23Eval_P :
    bw23Eval c i (MvPolynomial.X false) = two23Inv c i := by
  simp only [bw23Eval, MvPolynomial.eval₂Hom_X', bw23Values]

private theorem bw23Eval_Q :
    bw23Eval c i (MvPolynomial.X true) = two23Coeff c i (headFactor c i 2) * two23Open c i (adjacentQ c i) := by
  simp only [bw23Eval, MvPolynomial.eval₂Hom_X', bw23Values]

private theorem bw23Eval_kills : thirdPivotIdeal c i ≤ RingHom.ker (bw23Eval c i) := by
  have hy := (two23_away_y c i).trans
    (congrArg (fun x => two23Open c i (adjacentQ c i) * x) (two23_tail_map c i))
  have h := adjacent23_inverse_relations (two23Open c i (adjacentP c i))
    (two23Open c i (adjacentQ c i)) (two23Inv c i)
    (two23Coeff c i (headFactor c i 1)) (two23Coeff c i (headFactor c i 2))
    (two23Coeff c i (thirdTail c i)) (two23Coeff c i (2 * headFactor c i 0))
    (two23Coeff c i (headXPrime c i)) (two23Coeff c i (headYPrime c i))
    (two23_away_unit c i) (two23_away_mul c i) hy (two23_away_x c i)
  apply Ideal.span_le.mpr
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · apply RingHom.mem_ker.mpr
    rw [(bw23Eval c i).map_sub, (bw23Eval c i).map_mul, bw23Eval_P c i, bw23Eval_Q c i,
      bw23Eval_C c i (headFactor c i 2)]
    exact h.1
  · apply RingHom.mem_ker.mpr
    rw [(bw23Eval c i).map_sub, (bw23Eval c i).map_mul, bw23Eval_C c i (headYPrime c i),
      bw23Eval_Q c i, bw23Eval_C c i (thirdTail c i)]
    exact h.2.1
  · apply RingHom.mem_ker.mpr
    rw [(bw23Eval c i).map_add, (bw23Eval c i).map_mul, bw23Eval_C c i (headXPrime c i),
      bw23Eval_C c i ((2 * headFactor c i 0) * headFactor c i 1), bw23Eval_P c i, (two23Coeff c i).map_mul]
    exact h.2.2

private def bw23Map : ThirdPivot c i →+* SecondNextOpen c i :=
  Ideal.Quotient.lift (thirdPivotIdeal c i) (bw23Eval c i)
    (fun _ h => RingHom.mem_ker.mp (bw23Eval_kills c i h))

private theorem bw23Map_scalar (a : VChart c i) :
    bw23Map c i (thirdPivotScalar c i a) = two23Coeff c i a := by
  simpa only [bw23Map, thirdPivotScalar, RingHom.comp_apply, thirdPivotMk, Ideal.Quotient.lift_mk] using
    bw23Eval_C c i a

private theorem bw23Map_p : bw23Map c i (thirdPivotP c i) = two23Inv c i := by
  simpa only [bw23Map, thirdPivotP, thirdPivotMk, Ideal.Quotient.lift_mk] using bw23Eval_P c i

private theorem bw23Map_q : bw23Map c i (thirdPivotQ c i) = two23Coeff c i (headFactor c i 2) * two23Open c i (adjacentQ c i) := by
  simpa only [bw23Map, thirdPivotQ, thirdPivotMk, Ideal.Quotient.lift_mk] using bw23Eval_Q c i

private theorem fw23Map_unit : IsUnit (fw23Map c i (adjacentQ c i)) := by
  rw [fw23Map_q]
  exact isUnit_of_mul_eq_one _ _
    ((mul_comm (three23Inv c i) (three23Open c i (thirdPivotP c i))).trans
      (three23_away_unit c i))

private theorem bw23Map_unit : IsUnit (bw23Map c i (thirdPivotP c i)) := by
  rw [bw23Map_p]
  exact isUnit_of_mul_eq_one _ _
    ((mul_comm (two23Inv c i) (two23Open c i (adjacentQ c i))).trans (two23_away_unit c i))

def adjacent23ForwardHom : SecondNextOpen c i →+* ThirdPreviousOpen c i :=
  IsLocalization.Away.lift (S := SecondNextOpen c i) (g := fw23Map c i)
    (adjacentQ c i) (fw23Map_unit c i)

def adjacent23ReverseHom : ThirdPreviousOpen c i →+* SecondNextOpen c i :=
  IsLocalization.Away.lift (S := ThirdPreviousOpen c i) (g := bw23Map c i)
    (thirdPivotP c i) (bw23Map_unit c i)

private theorem fw23Loc_scalar (a : VChart c i) :
    adjacent23ForwardHom c i (two23Coeff c i a) = three23Coeff c i a :=
  (IsLocalization.Away.lift_eq (S := SecondNextOpen c i) (g := fw23Map c i)
    (adjacentQ c i) (fw23Map_unit c i) (adjacentScalar c i a)).trans (fw23Map_scalar c i a)

private theorem bw23Loc_scalar (a : VChart c i) :
    adjacent23ReverseHom c i (three23Coeff c i a) = two23Coeff c i a :=
  (IsLocalization.Away.lift_eq (S := ThirdPreviousOpen c i) (g := bw23Map c i)
    (thirdPivotP c i) (bw23Map_unit c i) (thirdPivotScalar c i a)).trans (bw23Map_scalar c i a)

private theorem fw23Loc_p :
    adjacent23ForwardHom c i (two23Open c i (adjacentP c i)) =
      three23Coeff c i (headFactor c i 1) * three23Open c i (thirdPivotP c i) :=
  (IsLocalization.Away.lift_eq (S := SecondNextOpen c i) (g := fw23Map c i)
    (adjacentQ c i) (fw23Map_unit c i) (adjacentP c i)).trans (fw23Map_p c i)

private theorem fw23Loc_q :
    adjacent23ForwardHom c i (two23Open c i (adjacentQ c i)) = three23Inv c i :=
  (IsLocalization.Away.lift_eq (S := SecondNextOpen c i) (g := fw23Map c i)
    (adjacentQ c i) (fw23Map_unit c i) (adjacentQ c i)).trans (fw23Map_q c i)

private theorem bw23Loc_p :
    adjacent23ReverseHom c i (three23Open c i (thirdPivotP c i)) = two23Inv c i :=
  (IsLocalization.Away.lift_eq (S := ThirdPreviousOpen c i) (g := bw23Map c i)
    (thirdPivotP c i) (bw23Map_unit c i) (thirdPivotP c i)).trans (bw23Map_p c i)

private theorem bw23Loc_q :
    adjacent23ReverseHom c i (three23Open c i (thirdPivotQ c i)) =
      two23Coeff c i (headFactor c i 2) * two23Open c i (adjacentQ c i) :=
  (IsLocalization.Away.lift_eq (S := ThirdPreviousOpen c i) (g := bw23Map c i)
    (thirdPivotP c i) (bw23Map_unit c i) (thirdPivotQ c i)).trans (bw23Map_q c i)

private theorem bw23Loc_inv : adjacent23ReverseHom c i (three23Inv c i) =
    two23Open c i (adjacentQ c i) := by
  have h := congrArg (adjacent23ReverseHom c i) (three23_away_unit c i)
  rw [(adjacent23ReverseHom c i).map_mul, bw23Loc_p c i, (adjacent23ReverseHom c i).map_one] at h
  exact next_inverse_fixed (two23Open c i (adjacentQ c i)) (two23Inv c i)
    (adjacent23ReverseHom c i (three23Inv c i)) (two23_away_unit c i) h

private theorem fw23Loc_inv : adjacent23ForwardHom c i (two23Inv c i) =
    three23Open c i (thirdPivotP c i) := by
  have h := congrArg (adjacent23ForwardHom c i) (two23_away_unit c i)
  rw [(adjacent23ForwardHom c i).map_mul, fw23Loc_q c i, (adjacent23ForwardHom c i).map_one] at h
  exact next_inverse_fixed (three23Open c i (thirdPivotP c i)) (three23Inv c i)
    (adjacent23ForwardHom c i (two23Inv c i)) (three23_away_unit c i) h

private theorem bwfw23_id :
    (adjacent23ReverseHom c i).comp (adjacent23ForwardHom c i) =
      RingHom.id (SecondNextOpen c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (adjacentQ c i))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change adjacent23ReverseHom c i (adjacent23ForwardHom c i (two23Coeff c i a)) =
      two23Coeff c i a
    exact (congrArg (adjacent23ReverseHom c i) (fw23Loc_scalar c i a)).trans (bw23Loc_scalar c i a)
  · intro j
    cases j
    · change adjacent23ReverseHom c i
        (adjacent23ForwardHom c i (two23Open c i (adjacentP c i))) = two23Open c i (adjacentP c i)
      calc
        _ = two23Coeff c i (headFactor c i 1) * two23Inv c i :=
          (congrArg (adjacent23ReverseHom c i) (fw23Loc_p c i)).trans
            (((adjacent23ReverseHom c i).map_mul _ _).trans
              (next_multiply (bw23Loc_scalar c i (headFactor c i 1)) (bw23Loc_p c i)))
        _ = _ := next_quotient_fixed _ _ _ _ (two23_away_unit c i)
          ((mul_comm _ _).trans (two23_away_mul c i))
    · change adjacent23ReverseHom c i
        (adjacent23ForwardHom c i (two23Open c i (adjacentQ c i))) = two23Open c i (adjacentQ c i)
      exact (congrArg (adjacent23ReverseHom c i) (fw23Loc_q c i)).trans (bw23Loc_inv c i)

private theorem fwbw23_id :
    (adjacent23ForwardHom c i).comp (adjacent23ReverseHom c i) =
      RingHom.id (ThirdPreviousOpen c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (thirdPivotP c i))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change adjacent23ForwardHom c i (adjacent23ReverseHom c i (three23Coeff c i a)) =
      three23Coeff c i a
    exact (congrArg (adjacent23ForwardHom c i) (bw23Loc_scalar c i a)).trans (fw23Loc_scalar c i a)
  · intro j
    cases j
    · change adjacent23ForwardHom c i
        (adjacent23ReverseHom c i (three23Open c i (thirdPivotP c i))) = three23Open c i (thirdPivotP c i)
      exact (congrArg (adjacent23ForwardHom c i) (bw23Loc_p c i)).trans (fw23Loc_inv c i)
    · change adjacent23ForwardHom c i
        (adjacent23ReverseHom c i (three23Open c i (thirdPivotQ c i))) = three23Open c i (thirdPivotQ c i)
      calc
        _ = three23Coeff c i (headFactor c i 2) * three23Inv c i :=
          (congrArg (adjacent23ForwardHom c i) (bw23Loc_q c i)).trans
            (((adjacent23ForwardHom c i).map_mul _ _).trans
              (next_multiply (fw23Loc_scalar c i (headFactor c i 2)) (fw23Loc_q c i)))
        _ = _ := next_quotient_fixed _ _ _ _ (three23_away_unit c i) (three23_away_mul c i)

/-- A₂ and A₃ agree on their actual adjacent ratio opens, not only on D(P_v). -/
def actual_adjacent23_overlap :=
  RingEquiv.ofRingHom (adjacent23ForwardHom c i) (adjacent23ReverseHom c i)
    (fwbw23_id c i) (bwfw23_id c i)

theorem actual_adjacent23_overlap_inverse_exact :
    Function.LeftInverse (adjacent23ReverseHom c i)
        (fun a : SecondNextOpen c i => actual_adjacent23_overlap c i a) ∧
    Function.RightInverse (adjacent23ReverseHom c i)
        (fun a : SecondNextOpen c i => actual_adjacent23_overlap c i a) := by
  constructor
  · intro a
    change adjacent23ReverseHom c i (adjacent23ForwardHom c i a) = a
    exact congrArg (fun F : SecondNextOpen c i →+* SecondNextOpen c i => F a) (bwfw23_id c i)
  · intro a
    change adjacent23ForwardHom c i (adjacent23ReverseHom c i a) = a
    exact congrArg (fun F : ThirdPreviousOpen c i →+* ThirdPreviousOpen c i => F a) (fwbw23_id c i)

theorem actual_adjacent23_scalars (a : VChart c i) :
    actual_adjacent23_overlap c i (two23Coeff c i a) = three23Coeff c i a ∧
      adjacent23ReverseHom c i (three23Coeff c i a) = two23Coeff c i a :=
  ⟨fw23Loc_scalar c i a, bw23Loc_scalar c i a⟩

theorem actual_adjacent23_coordinates :
    actual_adjacent23_overlap c i (two23Open c i (adjacentP c i)) =
        three23Coeff c i (headFactor c i 1) * three23Open c i (thirdPivotP c i) ∧
      actual_adjacent23_overlap c i (two23Open c i (adjacentQ c i)) = three23Inv c i ∧
      adjacent23ReverseHom c i (three23Open c i (thirdPivotP c i)) = two23Inv c i ∧
      adjacent23ReverseHom c i (three23Open c i (thirdPivotQ c i)) =
        two23Coeff c i (headFactor c i 2) * two23Open c i (adjacentQ c i) :=
  ⟨fw23Loc_p c i, fw23Loc_q c i, bw23Loc_p c i, bw23Loc_q c i⟩

/-- Both points are on the same actual A₂–A₃ overlap and agree under the
checked reverse chart map. They retain P_v=0, even though q₂ and p₃ are units.
The central-origin old-chart character supplies these algebraic conditions. -/
theorem adjacent23_point_off_product
    (χ : VChart c i →+* K)
    (h2 : χ (headFactor c i 1) = 0)
    (h3 : χ (headFactor c i 2) = 0)
    (hy : χ (headYPrime c i) = χ (nextTail c i))
    (hx : χ (headXPrime c i) = 0)
    (hp : χ (headPv c i) = 0) :
    ∃ pointTwo : SecondNextOpen c i →+* K, ∃ pointThree : ThirdPreviousOpen c i →+* K,
      pointThree = pointTwo.comp (adjacent23ReverseHom c i) ∧
      pointTwo (two23Open c i (adjacentP c i)) = 0 ∧
      pointTwo (two23Open c i (adjacentQ c i)) = 1 ∧
      pointThree (three23Open c i (thirdPivotP c i)) = 1 ∧
      pointThree (three23Open c i (thirdPivotQ c i)) = 0 ∧
      pointTwo (two23Coeff c i (headPv c i)) = 0 ∧
      pointThree (three23Coeff c i (headPv c i)) = 0 := by
  let vals : Bool → K := fun
    | false => 0
    | true => 1
  let E : MvPolynomial Bool (VChart c i) →+* K := MvPolynomial.eval₂Hom χ vals
  have eC (a : VChart c i) : E (MvPolynomial.C a) = χ a := by
    simp only [E, MvPolynomial.eval₂Hom_C]
  have eP : E (MvPolynomial.X false) = 0 := by
    simp only [E, MvPolynomial.eval₂Hom_X', vals]
  have eQ : E (MvPolynomial.X true) = 1 := by
    simp only [E, MvPolynomial.eval₂Hom_X', vals]
  have hE : adjacentIdeal c i ≤ RingHom.ker E := by
    apply Ideal.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · apply RingHom.mem_ker.mpr
      rw [E.map_sub, E.map_mul, eP, eQ, eC (headFactor c i 1), h2, zero_mul, sub_self]
    · apply RingHom.mem_ker.mpr
      rw [E.map_sub, E.map_mul, eQ, eC (headYPrime c i), eC (nextTail c i), one_mul, hy, sub_self]
    · apply RingHom.mem_ker.mpr
      rw [E.map_add, E.map_mul, eP, eC (headXPrime c i), hx, mul_zero, add_zero]
  let q : Adjacent c i →+* K :=
    Ideal.Quotient.lift (adjacentIdeal c i) E (fun _ h => RingHom.mem_ker.mp (hE h))
  have qP : q (adjacentP c i) = 0 := by
    simpa only [q, adjacentP, adjacentMk, Ideal.Quotient.lift_mk] using eP
  have qQ : q (adjacentQ c i) = 1 := by
    simpa only [q, adjacentQ, adjacentMk, Ideal.Quotient.lift_mk] using eQ
  have qC (a : VChart c i) : q (adjacentScalar c i a) = χ a := by
    simpa only [q, adjacentScalar, RingHom.comp_apply, adjacentMk, Ideal.Quotient.lift_mk] using eC a
  have hu : IsUnit (q (adjacentQ c i)) := qQ.symm ▸ isUnit_one
  let pointTwo := IsLocalization.Away.lift (S := SecondNextOpen c i) (g := q) (adjacentQ c i) hu
  have p2 : pointTwo (two23Open c i (adjacentP c i)) = 0 :=
    (IsLocalization.Away.lift_eq (S := SecondNextOpen c i) (g := q) (adjacentQ c i) hu
      (adjacentP c i)).trans qP
  have q2 : pointTwo (two23Open c i (adjacentQ c i)) = 1 :=
    (IsLocalization.Away.lift_eq (S := SecondNextOpen c i) (g := q) (adjacentQ c i) hu
      (adjacentQ c i)).trans qQ
  have c2 (a : VChart c i) : pointTwo (two23Coeff c i a) = χ a :=
    (IsLocalization.Away.lift_eq (S := SecondNextOpen c i) (g := q) (adjacentQ c i) hu
      (adjacentScalar c i a)).trans (qC a)
  have v2 : pointTwo (two23Inv c i) = 1 := by
    have h := congrArg pointTwo (two23_away_unit c i)
    rwa [pointTwo.map_mul, q2, one_mul, pointTwo.map_one] at h
  let pointThree := pointTwo.comp (adjacent23ReverseHom c i)
  have p3 : pointThree (three23Open c i (thirdPivotP c i)) = 1 :=
    (congrArg pointTwo (bw23Loc_p c i)).trans v2
  have q3 : pointThree (three23Open c i (thirdPivotQ c i)) = 0 := by
    change pointTwo (adjacent23ReverseHom c i (three23Open c i (thirdPivotQ c i))) = 0
    rw [bw23Loc_q c i, pointTwo.map_mul, c2, h3, zero_mul]
  have c3 : pointThree (three23Coeff c i (headPv c i)) = 0 :=
    (congrArg pointTwo (bw23Loc_scalar c i (headPv c i))).trans ((c2 (headPv c i)).trans hp)
  exact ⟨pointTwo, pointThree, rfl, p2, q2, p3, q3, (c2 (headPv c i)).trans hp, c3⟩

/-- The genuine A₁–A₂–A₃ triple open, obtained from the already checked
A₁–A₂ chart by also inverting the original factor ℓ₂. -/
abbrev FirstTripleOpen := Localization.Away (firstOpenScalar c i (headFactor c i 1))

def firstTripleOpenMap : FirstAdjacentOpen c i →+* FirstTripleOpen c i := algebraMap _ _

def firstTripleCoeff : VChart c i →+* FirstTripleOpen c i :=
  (firstTripleOpenMap c i).comp (firstOpenScalar c i)

def firstTripleW : FirstTripleOpen c i :=
  firstTripleOpenMap c i (firstOpenMap c i (headW c i))

def firstTripleWInv : FirstTripleOpen c i :=
  firstTripleOpenMap c i (overlapWInv c i)

def firstTripleL : FirstTripleOpen c i := firstTripleCoeff c i (headFactor c i 1)

def firstTripleLInv : FirstTripleOpen c i :=
  IsLocalization.Away.invSelf (S := FirstTripleOpen c i) (firstOpenScalar c i (headFactor c i 1))

private theorem firstTriple_w_unit : firstTripleW c i * firstTripleWInv c i = 1 := by
  have hw : firstOpenMap c i (headW c i) * overlapWInv c i = 1 :=
    IsLocalization.Away.mul_invSelf (S := FirstAdjacentOpen c i) (headW c i)
  have h := congrArg (firstTripleOpenMap c i) hw
  rw [(firstTripleOpenMap c i).map_mul, (firstTripleOpenMap c i).map_one] at h
  exact h

private theorem firstTriple_l_unit : firstTripleL c i * firstTripleLInv c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := FirstTripleOpen c i) (firstOpenScalar c i (headFactor c i 1))

private def old12Reverse : SecondAdjacentOpen c i →+* FirstAdjacentOpen c i :=
  @next_reverseHom (FirstAdjacentOpen c i) (SecondAdjacentOpen c i) _ _
    (actual_adjacent_overlap c i)

private theorem old12Reverse_read (a : SecondAdjacentOpen c i) :
    old12Reverse c i a = actual_adjacent_overlap_inverse c i a :=
  @next_reverse_read (FirstAdjacentOpen c i) (SecondAdjacentOpen c i) _ _
    (actual_adjacent_overlap c i) (actual_adjacent_overlap_inverse c i)
      (actual_adjacent_overlap_inverse_exact c i).2 a

private def firstTripleFromA2 : Adjacent c i →+* FirstTripleOpen c i :=
  (firstTripleOpenMap c i).comp ((old12Reverse c i).comp (secondOpenMap c i))

private theorem firstTripleFromA2_scalar (a : VChart c i) :
    firstTripleFromA2 c i (adjacentScalar c i a) = firstTripleCoeff c i a := by
  change firstTripleOpenMap c i (old12Reverse c i (secondOpenScalar c i a)) =
    firstTripleOpenMap c i (firstOpenScalar c i a)
  exact congrArg (firstTripleOpenMap c i)
    ((old12Reverse_read c i _).trans (adjacent_overlap_inverse_old_scalar c i a))

private theorem firstTripleFromA2_p :
    firstTripleFromA2 c i (adjacentP c i) = firstTripleWInv c i := by
  change firstTripleOpenMap c i (old12Reverse c i (secondOpenMap c i (adjacentP c i))) =
    firstTripleOpenMap c i (overlapWInv c i)
  exact congrArg (firstTripleOpenMap c i)
    ((old12Reverse_read c i _).trans (adjacent_overlap_inverse_p c i))

private theorem firstTripleFromA2_q :
    firstTripleFromA2 c i (adjacentQ c i) = firstTripleL c i * firstTripleW c i := by
  change firstTripleOpenMap c i (old12Reverse c i (secondOpenMap c i (adjacentQ c i))) = _
  exact (congrArg (firstTripleOpenMap c i)
    ((old12Reverse_read c i _).trans (adjacent_overlap_inverse_q c i))).trans
      ((firstTripleOpenMap c i).map_mul _ _)

private theorem firstTripleFromA2_unit : IsUnit (firstTripleFromA2 c i (adjacentQ c i)) := by
  rw [firstTripleFromA2_q]
  exact isUnit_of_mul_eq_one _ _ (next_explicit_inv_product _ _ _ _
    (firstTriple_l_unit c i) (firstTriple_w_unit c i))

def firstTripleFromTwo : SecondNextOpen c i →+* FirstTripleOpen c i :=
  IsLocalization.Away.lift (S := SecondNextOpen c i) (g := firstTripleFromA2 c i)
    (adjacentQ c i) (firstTripleFromA2_unit c i)

private theorem firstTripleFromTwo_scalar (a : VChart c i) :
    firstTripleFromTwo c i (two23Coeff c i a) = firstTripleCoeff c i a :=
  (IsLocalization.Away.lift_eq (S := SecondNextOpen c i) (g := firstTripleFromA2 c i)
    (adjacentQ c i) (firstTripleFromA2_unit c i) (adjacentScalar c i a)).trans
    (firstTripleFromA2_scalar c i a)

theorem actual_adjacent123_middle_p :
    firstTripleFromTwo c i (two23Open c i (adjacentP c i)) = firstTripleWInv c i :=
  (IsLocalization.Away.lift_eq (S := SecondNextOpen c i) (g := firstTripleFromA2 c i)
    (adjacentQ c i) (firstTripleFromA2_unit c i) (adjacentP c i)).trans
    (firstTripleFromA2_p c i)

private theorem firstTripleFromTwo_q :
    firstTripleFromTwo c i (two23Open c i (adjacentQ c i)) = firstTripleL c i * firstTripleW c i :=
  (IsLocalization.Away.lift_eq (S := SecondNextOpen c i) (g := firstTripleFromA2 c i)
    (adjacentQ c i) (firstTripleFromA2_unit c i) (adjacentQ c i)).trans (firstTripleFromA2_q c i)

private theorem firstTripleFromTwo_inv :
    firstTripleFromTwo c i (two23Inv c i) = firstTripleLInv c i * firstTripleWInv c i := by
  have h := congrArg (firstTripleFromTwo c i) (two23_away_unit c i)
  rw [(firstTripleFromTwo c i).map_mul, firstTripleFromTwo_q c i, (firstTripleFromTwo c i).map_one] at h
  have s := next_explicit_inv_product _ _ _ _ (firstTriple_l_unit c i) (firstTriple_w_unit c i)
  exact next_inverse_fixed (firstTripleLInv c i * firstTripleWInv c i)
    (firstTripleL c i * firstTripleW c i) (firstTripleFromTwo c i (two23Inv c i))
    ((mul_comm _ _).trans s) h

def firstTripleFromThree : ThirdPreviousOpen c i →+* FirstTripleOpen c i :=
  (firstTripleFromTwo c i).comp (adjacent23ReverseHom c i)

/-- On the exact triple, the A₃→A₂→A₁ pullback is the original direct
graph-coordinate rule p₃=(ℓ₂w)⁻¹, q₃=ℓ₃ℓ₂w, on the old C_v as well. -/
theorem actual_adjacent123_ratio_cocycle :
    (∀ a : VChart c i, firstTripleFromThree c i (three23Coeff c i a) = firstTripleCoeff c i a) ∧
      firstTripleFromThree c i (three23Open c i (thirdPivotP c i)) =
        firstTripleLInv c i * firstTripleWInv c i ∧
      firstTripleFromThree c i (three23Open c i (thirdPivotQ c i)) =
        firstTripleCoeff c i (headFactor c i 2) * (firstTripleL c i * firstTripleW c i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact (congrArg (firstTripleFromTwo c i) (bw23Loc_scalar c i a)).trans
      (firstTripleFromTwo_scalar c i a)
  · exact (congrArg (firstTripleFromTwo c i) (bw23Loc_p c i)).trans (firstTripleFromTwo_inv c i)
  · exact (congrArg (firstTripleFromTwo c i) (bw23Loc_q c i)).trans
      (((firstTripleFromTwo c i).map_mul _ _).trans
        (next_multiply (firstTripleFromTwo_scalar c i (headFactor c i 2)) (firstTripleFromTwo_q c i)))

/-- No comparison map with the literal original direct readings can give
another answer on this triple. Unlike postulating GlueData, every reading
in the conclusion of the cocycle above has already been constructed. -/
theorem actual_adjacent123_unique
    (f : ThirdPreviousOpen c i →+* FirstTripleOpen c i)
    (hC : ∀ a : VChart c i, f (three23Coeff c i a) = firstTripleCoeff c i a)
    (hp : f (three23Open c i (thirdPivotP c i)) = firstTripleLInv c i * firstTripleWInv c i)
    (hq : f (three23Open c i (thirdPivotQ c i)) =
      firstTripleCoeff c i (headFactor c i 2) * (firstTripleL c i * firstTripleW c i)) :
    f = firstTripleFromThree c i := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (thirdPivotP c i))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change f (three23Coeff c i a) = firstTripleFromThree c i (three23Coeff c i a)
    exact (hC a).trans (((actual_adjacent123_ratio_cocycle c i).1 a).symm)
  · intro j
    cases j
    · change f (three23Open c i (thirdPivotP c i)) =
        firstTripleFromThree c i (three23Open c i (thirdPivotP c i))
      exact hp.trans (actual_adjacent123_ratio_cocycle c i).2.1.symm
    · change f (three23Open c i (thirdPivotQ c i)) =
        firstTripleFromThree c i (three23Open c i (thirdPivotQ c i))
      exact hq.trans (actual_adjacent123_ratio_cocycle c i).2.2.symm

end Actual

#print axioms adjacent23_tail_exact
#print axioms actual_adjacent23_overlap
#print axioms actual_adjacent23_overlap_inverse_exact
#print axioms actual_adjacent23_scalars
#print axioms actual_adjacent23_coordinates
#print axioms adjacent23_point_off_product
#print axioms actual_adjacent123_middle_p
#print axioms actual_adjacent123_ratio_cocycle
#print axioms actual_adjacent123_unique

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
