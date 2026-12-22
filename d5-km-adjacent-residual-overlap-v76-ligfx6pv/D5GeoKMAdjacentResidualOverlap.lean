import D5GeoKMResidualHeadEvalOnly
import Mathlib.Algebra.MvPolynomial.Eval

/-! The actual adjacent original D₅ residual graph overlap, D(w) in A₁ and
D(p₂) in A₂. The graph closure and the six-chart cover are separate; P_v is
not inverted here. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
open scoped BigOperators
universe u

private theorem adjacent_to_first_relations {B : Type u} [CommRing B]
    (s si t l q x y m : B) (hu : s * si = 1) (hst : s * t = l)
    (hy : y = t * q) (hx : x + m * s = 0) :
    y - si * (l * q) = 0 ∧ x * si + m = 0 := by
  constructor
  · rw [hy, ← hst]
    have h : si * (s * t * q) = t * q := by
      calc
        _ = (s * si) * (t * q) := by ring
        _ = _ := by rw [hu, one_mul]
    rw [h, sub_self]
  · have h := congrArg (fun a : B => a * si) hx
    simpa only [add_mul, mul_assoc m s si, hu, mul_one, zero_mul] using h

private theorem adjacent_from_first_relations {B : Type u} [CommRing B]
    (w wi l q x y m : B) (hu : w * wi = 1) (hy : y = w * (l * q))
    (hx : x * w + m = 0) :
    wi * (l * w) - l = 0 ∧ y - (l * w) * q = 0 ∧ x + m * wi = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : wi * (l * w) = l := by
      calc
        _ = l * (w * wi) := by ring
        _ = _ := by rw [hu, mul_one]
    rw [h, sub_self]
  · rw [hy]
    ring
  · have h := congrArg (fun a : B => a * wi) hx
    simpa only [add_mul, mul_assoc x w wi, hu, mul_one, zero_mul] using h

private abbrev adjacentImageAddMulZero {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x m s : A) : Prop := f x + f m * f s = 0

private abbrev adjacentImageMulAddZero {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x w m : A) : Prop := f x * f w + f m = 0

private theorem adjacent_map_addmul {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x m s : A) (h : x + m * s = 0) :
    adjacentImageAddMulZero f x m s := by
  simpa only [f.map_add, f.map_mul, f.map_zero] using congrArg f h

private theorem adjacent_map_muladd {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x w m : A) (h : x * w + m = 0) :
    adjacentImageMulAddZero f x w m := by
  simpa only [f.map_add, f.map_mul, f.map_zero] using congrArg f h

private theorem adjacent_mul_values {B : Type u} [CommRing B]
    {a a' b b' : B} (h : a = a') (k : b = b') : a * b = a' * b' :=
  congrArg₂ (· * ·) h k

private theorem adjacent_reciprocal_fixed {B : Type u} [CommRing B]
    (x xi z : B) (h : x * xi = 1) (hz : xi * z = 1) : z = x := by
  calc
    z = (x * xi) * z := by rw [h, one_mul]
    _ = x * (xi * z) := mul_assoc _ _ _
    _ = x := by rw [hz, mul_one]

private theorem adjacent_ratio_fixed {B : Type u} [CommRing B]
    (s si t l : B) (hu : s * si = 1) (h : s * t = l) : l * si = t := by
  calc
    l * si = (s * t) * si := by rw [h]
    _ = t * (s * si) := by ring
    _ = t := by rw [hu, mul_one]

section Actual
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z^2 = -1})

def nextTail : VChart c i := ∏ j : Fin 3, headFactor c i j.succ.succ

theorem next_tail_factor :
    headTailQ c i = headFactor c i 1 * nextTail c i := by
  unfold headTailQ nextTail
  exact Fin.prod_univ_succ (fun j : Fin 4 => headFactor c i j.succ)

/-- Variables false/true are, respectively, the original p₂=v₁/u₁ and q₂=u₂/v₂. -/
def adjacentIdeal : Ideal (MvPolynomial Bool (VChart c i)) :=
  Ideal.span ({MvPolynomial.X false * MvPolynomial.X true - MvPolynomial.C (headFactor c i 1),
    MvPolynomial.C (headYPrime c i) - MvPolynomial.X true * MvPolynomial.C (nextTail c i),
    MvPolynomial.C (headXPrime c i) + MvPolynomial.C (2 * headFactor c i 0) * MvPolynomial.X false} :
    Set (MvPolynomial Bool (VChart c i)))

abbrev Adjacent := MvPolynomial Bool (VChart c i) ⧸ adjacentIdeal c i

def adjacentMk : MvPolynomial Bool (VChart c i) →+* Adjacent c i :=
  Ideal.Quotient.mk (adjacentIdeal c i)

def adjacentScalar : VChart c i →+* Adjacent c i :=
  (adjacentMk c i).comp MvPolynomial.C

def adjacentP : Adjacent c i := adjacentMk c i (MvPolynomial.X false)
def adjacentQ : Adjacent c i := adjacentMk c i (MvPolynomial.X true)

private theorem adjacent_mul_relation :
    adjacentP c i * adjacentQ c i = adjacentScalar c i (headFactor c i 1) := by
  apply sub_eq_zero.mp
  change adjacentMk c i (MvPolynomial.X false) * adjacentMk c i (MvPolynomial.X true) -
    adjacentMk c i (MvPolynomial.C (headFactor c i 1)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem adjacent_y_relation :
    adjacentScalar c i (headYPrime c i) = adjacentQ c i * adjacentScalar c i (nextTail c i) := by
  apply sub_eq_zero.mp
  change adjacentMk c i (MvPolynomial.C (headYPrime c i)) -
    adjacentMk c i (MvPolynomial.X true) * adjacentMk c i (MvPolynomial.C (nextTail c i)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem adjacent_x_relation :
    adjacentScalar c i (headXPrime c i) +
      adjacentScalar c i (2 * headFactor c i 0) * adjacentP c i = 0 := by
  change adjacentMk c i (MvPolynomial.C (headXPrime c i)) +
    adjacentMk c i (MvPolynomial.C (2 * headFactor c i 0)) * adjacentMk c i (MvPolynomial.X false) = 0
  rw [← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem head_overlap_y_relation :
    headScalar c i (headYPrime c i) = headW c i * headScalar c i (headTailQ c i) := by
  apply sub_eq_zero.mp
  change headMk c i (Polynomial.C (headYPrime c i)) - headMk c i Polynomial.X *
    headMk c i (Polynomial.C (headTailQ c i)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem head_overlap_x_relation :
    headScalar c i (headXPrime c i) * headW c i + headScalar c i (2 * headFactor c i 0) = 0 := by
  change headMk c i (Polynomial.C (headXPrime c i)) * headMk c i Polynomial.X +
    headMk c i (Polynomial.C (2 * headFactor c i 0)) = 0
  rw [← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

abbrev FirstAdjacentOpen := Localization.Away (headW c i)
abbrev SecondAdjacentOpen := Localization.Away (adjacentP c i)

def firstOpenMap : Head c i →+* FirstAdjacentOpen c i := algebraMap _ _
def secondOpenMap : Adjacent c i →+* SecondAdjacentOpen c i := algebraMap _ _

def firstOpenScalar : VChart c i →+* FirstAdjacentOpen c i :=
  (firstOpenMap c i).comp (headScalar c i)

def secondOpenScalar : VChart c i →+* SecondAdjacentOpen c i :=
  (secondOpenMap c i).comp (adjacentScalar c i)

def overlapWInv : FirstAdjacentOpen c i :=
  IsLocalization.Away.invSelf (S := FirstAdjacentOpen c i) (headW c i)

def overlapPInv : SecondAdjacentOpen c i :=
  IsLocalization.Away.invSelf (S := SecondAdjacentOpen c i) (adjacentP c i)

private theorem first_unit_mul :
    firstOpenMap c i (headW c i) * overlapWInv c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := FirstAdjacentOpen c i) (headW c i)

private theorem second_unit_mul :
    secondOpenMap c i (adjacentP c i) * overlapPInv c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := SecondAdjacentOpen c i) (adjacentP c i)

private theorem second_product :
    secondOpenMap c i (adjacentP c i) * secondOpenMap c i (adjacentQ c i) =
      secondOpenScalar c i (headFactor c i 1) := by
  have h := congrArg (secondOpenMap c i) (adjacent_mul_relation c i)
  rw [(secondOpenMap c i).map_mul] at h
  exact h

private theorem second_y :
    secondOpenScalar c i (headYPrime c i) =
      secondOpenMap c i (adjacentQ c i) * secondOpenScalar c i (nextTail c i) := by
  have h := congrArg (secondOpenMap c i) (adjacent_y_relation c i)
  rw [(secondOpenMap c i).map_mul] at h
  exact h

private theorem second_x :
    adjacentImageAddMulZero (secondOpenMap c i) (adjacentScalar c i (headXPrime c i))
      (adjacentScalar c i (2 * headFactor c i 0)) (adjacentP c i) :=
  adjacent_map_addmul (secondOpenMap c i) (adjacentScalar c i (headXPrime c i))
    (adjacentScalar c i (2 * headFactor c i 0)) (adjacentP c i) (adjacent_x_relation c i)

private theorem first_y :
    firstOpenScalar c i (headYPrime c i) =
      firstOpenMap c i (headW c i) * (firstOpenScalar c i (headFactor c i 1) *
        firstOpenScalar c i (nextTail c i)) := by
  have h := congrArg (firstOpenMap c i) (head_overlap_y_relation c i)
  rw [(firstOpenMap c i).map_mul] at h
  change firstOpenScalar c i (headYPrime c i) =
    firstOpenMap c i (headW c i) * firstOpenScalar c i (headTailQ c i) at h
  have q := congrArg (firstOpenScalar c i) (next_tail_factor c i)
  rw [(firstOpenScalar c i).map_mul] at q
  exact h.trans (congrArg (fun x => firstOpenMap c i (headW c i) * x) q)

private theorem first_x :
    adjacentImageMulAddZero (firstOpenMap c i) (headScalar c i (headXPrime c i))
      (headW c i) (headScalar c i (2 * headFactor c i 0)) :=
  adjacent_map_muladd (firstOpenMap c i) (headScalar c i (headXPrime c i))
    (headW c i) (headScalar c i (2 * headFactor c i 0)) (head_overlap_x_relation c i)

private def firstEval : Polynomial (VChart c i) →+* SecondAdjacentOpen c i :=
  Polynomial.eval₂RingHom (secondOpenScalar c i) (overlapPInv c i)

private theorem firstEval_C (a : VChart c i) :
    firstEval c i (Polynomial.C a) = secondOpenScalar c i a := by
  simp only [firstEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

private theorem firstEval_X : firstEval c i Polynomial.X = overlapPInv c i := by
  simp only [firstEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem firstEval_kills : headIdeal c i ≤ RingHom.ker (firstEval c i) := by
  have h := adjacent_to_first_relations (secondOpenMap c i (adjacentP c i)) (overlapPInv c i)
    (secondOpenMap c i (adjacentQ c i)) (secondOpenScalar c i (headFactor c i 1))
    (secondOpenScalar c i (nextTail c i)) (secondOpenScalar c i (headXPrime c i))
    (secondOpenScalar c i (headYPrime c i)) (secondOpenScalar c i (2 * headFactor c i 0))
    (second_unit_mul c i) (second_product c i) (second_y c i) (second_x c i)
  apply Ideal.span_le.mpr
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · apply RingHom.mem_ker.mpr
    rw [(firstEval c i).map_sub, (firstEval c i).map_mul, firstEval_C c i (headYPrime c i),
      firstEval_X c i, firstEval_C c i (headTailQ c i)]
    have q := congrArg (secondOpenScalar c i) (next_tail_factor c i)
    rw [(secondOpenScalar c i).map_mul] at q
    rw [q]
    exact h.1
  · apply RingHom.mem_ker.mpr
    rw [(firstEval c i).map_add, (firstEval c i).map_mul, firstEval_C c i (headXPrime c i),
      firstEval_X c i, firstEval_C c i (2 * headFactor c i 0)]
    exact h.2

private def secondValues : Bool → FirstAdjacentOpen c i
  | false => overlapWInv c i
  | true => firstOpenScalar c i (headFactor c i 1) * firstOpenMap c i (headW c i)

private def secondEval : MvPolynomial Bool (VChart c i) →+* FirstAdjacentOpen c i :=
  MvPolynomial.eval₂Hom (firstOpenScalar c i) (secondValues c i)

private theorem secondEval_C (a : VChart c i) :
    secondEval c i (MvPolynomial.C a) = firstOpenScalar c i a := by
  simp only [secondEval, MvPolynomial.eval₂Hom_C]

private theorem secondEval_P : secondEval c i (MvPolynomial.X false) = overlapWInv c i := by
  simp only [secondEval, MvPolynomial.eval₂Hom_X', secondValues]

private theorem secondEval_Q : secondEval c i (MvPolynomial.X true) =
    firstOpenScalar c i (headFactor c i 1) * firstOpenMap c i (headW c i) := by
  simp only [secondEval, MvPolynomial.eval₂Hom_X', secondValues]

private theorem secondEval_kills : adjacentIdeal c i ≤ RingHom.ker (secondEval c i) := by
  have h := adjacent_from_first_relations (firstOpenMap c i (headW c i)) (overlapWInv c i)
    (firstOpenScalar c i (headFactor c i 1)) (firstOpenScalar c i (nextTail c i))
    (firstOpenScalar c i (headXPrime c i)) (firstOpenScalar c i (headYPrime c i))
    (firstOpenScalar c i (2 * headFactor c i 0)) (first_unit_mul c i) (first_y c i) (first_x c i)
  apply Ideal.span_le.mpr
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · apply RingHom.mem_ker.mpr
    rw [(secondEval c i).map_sub, (secondEval c i).map_mul, secondEval_P c i, secondEval_Q c i,
      secondEval_C c i (headFactor c i 1)]
    exact h.1
  · apply RingHom.mem_ker.mpr
    rw [(secondEval c i).map_sub, (secondEval c i).map_mul, secondEval_C c i (headYPrime c i),
      secondEval_Q c i, secondEval_C c i (nextTail c i)]
    exact h.2.1
  · apply RingHom.mem_ker.mpr
    rw [(secondEval c i).map_add, (secondEval c i).map_mul, secondEval_C c i (headXPrime c i),
      secondEval_C c i (2 * headFactor c i 0), secondEval_P c i]
    exact h.2.2

private def firstMap : Head c i →+* SecondAdjacentOpen c i :=
  Ideal.Quotient.lift (headIdeal c i) (firstEval c i)
    (fun _ h => RingHom.mem_ker.mp (firstEval_kills c i h))

private def secondMap : Adjacent c i →+* FirstAdjacentOpen c i :=
  Ideal.Quotient.lift (adjacentIdeal c i) (secondEval c i)
    (fun _ h => RingHom.mem_ker.mp (secondEval_kills c i h))

private theorem firstMap_scalar (a : VChart c i) :
    firstMap c i (headScalar c i a) = secondOpenScalar c i a := by
  simpa only [firstMap, headScalar, RingHom.comp_apply, headMk, Ideal.Quotient.lift_mk] using
    firstEval_C c i a

private theorem firstMap_w : firstMap c i (headW c i) = overlapPInv c i := by
  simpa only [firstMap, headW, headMk, Ideal.Quotient.lift_mk] using firstEval_X c i

private theorem secondMap_scalar (a : VChart c i) :
    secondMap c i (adjacentScalar c i a) = firstOpenScalar c i a := by
  simpa only [secondMap, adjacentScalar, RingHom.comp_apply, adjacentMk, Ideal.Quotient.lift_mk] using
    secondEval_C c i a

private theorem secondMap_p : secondMap c i (adjacentP c i) = overlapWInv c i := by
  simpa only [secondMap, adjacentP, adjacentMk, Ideal.Quotient.lift_mk] using secondEval_P c i

private theorem secondMap_q : secondMap c i (adjacentQ c i) =
    firstOpenScalar c i (headFactor c i 1) * firstOpenMap c i (headW c i) := by
  simpa only [secondMap, adjacentQ, adjacentMk, Ideal.Quotient.lift_mk] using secondEval_Q c i

private theorem firstMap_unit : IsUnit (firstMap c i (headW c i)) := by
  rw [firstMap_w]
  exact isUnit_of_mul_eq_one _ _
    ((mul_comm (overlapPInv c i) (secondOpenMap c i (adjacentP c i))).trans (second_unit_mul c i))

private theorem secondMap_unit : IsUnit (secondMap c i (adjacentP c i)) := by
  rw [secondMap_p]
  exact isUnit_of_mul_eq_one _ _
    ((mul_comm (overlapWInv c i) (firstOpenMap c i (headW c i))).trans (first_unit_mul c i))

private def firstLoc : FirstAdjacentOpen c i →+* SecondAdjacentOpen c i :=
  IsLocalization.Away.lift (S := FirstAdjacentOpen c i) (g := firstMap c i)
    (headW c i) (firstMap_unit c i)

private def secondLoc : SecondAdjacentOpen c i →+* FirstAdjacentOpen c i :=
  IsLocalization.Away.lift (S := SecondAdjacentOpen c i) (g := secondMap c i)
    (adjacentP c i) (secondMap_unit c i)

private theorem firstLoc_scalar (a : VChart c i) :
    firstLoc c i (firstOpenScalar c i a) = secondOpenScalar c i a :=
  (IsLocalization.Away.lift_eq (S := FirstAdjacentOpen c i) (g := firstMap c i)
    (headW c i) (firstMap_unit c i) (headScalar c i a)).trans (firstMap_scalar c i a)

private theorem firstLoc_w : firstLoc c i (firstOpenMap c i (headW c i)) = overlapPInv c i :=
  (IsLocalization.Away.lift_eq (S := FirstAdjacentOpen c i) (g := firstMap c i)
    (headW c i) (firstMap_unit c i) (headW c i)).trans (firstMap_w c i)

private theorem secondLoc_scalar (a : VChart c i) :
    secondLoc c i (secondOpenScalar c i a) = firstOpenScalar c i a :=
  (IsLocalization.Away.lift_eq (S := SecondAdjacentOpen c i) (g := secondMap c i)
    (adjacentP c i) (secondMap_unit c i) (adjacentScalar c i a)).trans (secondMap_scalar c i a)

private theorem secondLoc_p : secondLoc c i (secondOpenMap c i (adjacentP c i)) = overlapWInv c i :=
  (IsLocalization.Away.lift_eq (S := SecondAdjacentOpen c i) (g := secondMap c i)
    (adjacentP c i) (secondMap_unit c i) (adjacentP c i)).trans (secondMap_p c i)

private theorem secondLoc_q : secondLoc c i (secondOpenMap c i (adjacentQ c i)) =
    firstOpenScalar c i (headFactor c i 1) * firstOpenMap c i (headW c i) :=
  (IsLocalization.Away.lift_eq (S := SecondAdjacentOpen c i) (g := secondMap c i)
    (adjacentP c i) (secondMap_unit c i) (adjacentQ c i)).trans (secondMap_q c i)

private theorem secondLoc_pInv :
    secondLoc c i (overlapPInv c i) = firstOpenMap c i (headW c i) := by
  have h := congrArg (secondLoc c i) (second_unit_mul c i)
  rw [(secondLoc c i).map_mul, secondLoc_p c i, (secondLoc c i).map_one] at h
  exact adjacent_reciprocal_fixed (firstOpenMap c i (headW c i)) (overlapWInv c i)
    (secondLoc c i (overlapPInv c i)) (first_unit_mul c i) h

private theorem firstLoc_wInv :
    firstLoc c i (overlapWInv c i) = secondOpenMap c i (adjacentP c i) := by
  have h := congrArg (firstLoc c i) (first_unit_mul c i)
  rw [(firstLoc c i).map_mul, firstLoc_w c i, (firstLoc c i).map_one] at h
  exact adjacent_reciprocal_fixed (secondOpenMap c i (adjacentP c i)) (overlapPInv c i)
    (firstLoc c i (overlapWInv c i)) (second_unit_mul c i) h

private theorem first_two_sided :
    (secondLoc c i).comp (firstLoc c i) = RingHom.id (FirstAdjacentOpen c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (headW c i))
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change secondLoc c i (firstLoc c i (firstOpenScalar c i a)) = firstOpenScalar c i a
    exact (congrArg (secondLoc c i) (firstLoc_scalar c i a)).trans (secondLoc_scalar c i a)
  · change secondLoc c i (firstLoc c i (firstOpenMap c i (headW c i))) =
      firstOpenMap c i (headW c i)
    exact (congrArg (secondLoc c i) (firstLoc_w c i)).trans (secondLoc_pInv c i)

private theorem second_two_sided :
    (firstLoc c i).comp (secondLoc c i) = RingHom.id (SecondAdjacentOpen c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (adjacentP c i))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change firstLoc c i (secondLoc c i (secondOpenScalar c i a)) = secondOpenScalar c i a
    exact (congrArg (firstLoc c i) (secondLoc_scalar c i a)).trans (firstLoc_scalar c i a)
  · intro j
    cases j
    · change firstLoc c i (secondLoc c i (secondOpenMap c i (adjacentP c i))) =
        secondOpenMap c i (adjacentP c i)
      exact (congrArg (firstLoc c i) (secondLoc_p c i)).trans (firstLoc_wInv c i)
    · change firstLoc c i (secondLoc c i (secondOpenMap c i (adjacentQ c i))) =
        secondOpenMap c i (adjacentQ c i)
      exact (congrArg (firstLoc c i) (secondLoc_q c i)).trans
        (((firstLoc c i).map_mul (firstOpenScalar c i (headFactor c i 1))
            (firstOpenMap c i (headW c i))).trans
          ((adjacent_mul_values (firstLoc_scalar c i (headFactor c i 1)) (firstLoc_w c i)).trans
            (adjacent_ratio_fixed (secondOpenMap c i (adjacentP c i)) (overlapPInv c i)
              (secondOpenMap c i (adjacentQ c i)) (secondOpenScalar c i (headFactor c i 1))
              (second_unit_mul c i) (second_product c i))))

/-- The exact adjacent residual overlap. No product-unit localization occurs. -/
def actual_adjacent_overlap :=
  RingEquiv.ofRingHom (firstLoc c i) (secondLoc c i) (second_two_sided c i) (first_two_sided c i)

/-- The very second-to-first localization hom used to construct
`actual_adjacent_overlap`, with its underlying function. -/
def actual_adjacent_overlap_inverse : SecondAdjacentOpen c i → FirstAdjacentOpen c i :=
  secondLoc c i

/-- Both inverse laws for the same exported adjacent ring equivalence, proved
using the two exact localization composites used in its constructor. -/
theorem actual_adjacent_overlap_inverse_exact :
    Function.LeftInverse (actual_adjacent_overlap_inverse c i)
        (fun a : FirstAdjacentOpen c i => actual_adjacent_overlap c i a) ∧
    Function.RightInverse (actual_adjacent_overlap_inverse c i)
        (fun a : FirstAdjacentOpen c i => actual_adjacent_overlap c i a) := by
  constructor
  · intro a
    change secondLoc c i (firstLoc c i a) = a
    exact congrArg (fun F : FirstAdjacentOpen c i →+* FirstAdjacentOpen c i => F a)
      (first_two_sided c i)
  · intro a
    change firstLoc c i (secondLoc c i a) = a
    exact congrArg (fun F : SecondAdjacentOpen c i →+* SecondAdjacentOpen c i => F a)
      (second_two_sided c i)

theorem adjacent_overlap_old_scalar (a : VChart c i) :
    actual_adjacent_overlap c i (firstOpenScalar c i a) = secondOpenScalar c i a :=
  firstLoc_scalar c i a

theorem adjacent_overlap_inverse_old_scalar (a : VChart c i) :
    actual_adjacent_overlap_inverse c i (secondOpenScalar c i a) = firstOpenScalar c i a :=
  secondLoc_scalar c i a

theorem adjacent_overlap_w :
    actual_adjacent_overlap c i (firstOpenMap c i (headW c i)) = overlapPInv c i :=
  firstLoc_w c i

theorem adjacent_overlap_inverse_p :
    actual_adjacent_overlap_inverse c i (secondOpenMap c i (adjacentP c i)) = overlapWInv c i :=
  secondLoc_p c i

theorem adjacent_overlap_inverse_q :
    actual_adjacent_overlap_inverse c i (secondOpenMap c i (adjacentQ c i)) =
      firstOpenScalar c i (headFactor c i 1) * firstOpenMap c i (headW c i) :=
  secondLoc_q c i

/-- This criterion is met by the actual central origin of the old v-chart:
there U, the old Xhat/Yhat/Zhat, and the five Cartan b_j all vanish. It then
gives w=1 and P_v=0 in this very adjacent open, not in a different quotient. -/
theorem adjacent_point_off_product
    (χ : VChart c i →+* K)
    (hy : χ (headYPrime c i) = χ (headTailQ c i))
    (hx : χ (headXPrime c i) + χ (2 * headFactor c i 0) = 0)
    (hp : χ (headPv c i) = 0) :
    ∃ point : FirstAdjacentOpen c i →+* K,
      point (firstOpenMap c i (headW c i)) = 1 ∧ point (firstOpenScalar c i (headPv c i)) = 0 := by
  let e : Polynomial (VChart c i) →+* K := Polynomial.eval₂RingHom χ 1
  have eC (a : VChart c i) : e (Polynomial.C a) = χ a := by
    simp only [e, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have eX : e Polynomial.X = 1 := by
    simp only [e, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have he : headIdeal c i ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · apply RingHom.mem_ker.mpr
      rw [e.map_sub, e.map_mul, eC (headYPrime c i), eX, eC (headTailQ c i), one_mul, hy, sub_self]
    · apply RingHom.mem_ker.mpr
      rw [e.map_add, e.map_mul, eC (headXPrime c i), eX, eC (2 * headFactor c i 0), mul_one]
      exact hx
  let q : Head c i →+* K :=
    Ideal.Quotient.lift (headIdeal c i) e (fun _ h => RingHom.mem_ker.mp (he h))
  have qw : q (headW c i) = 1 := by
    simpa only [q, headW, headMk, Ideal.Quotient.lift_mk] using eX
  have qsc (a : VChart c i) : q (headScalar c i a) = χ a := by
    simpa only [q, headScalar, RingHom.comp_apply, headMk, Ideal.Quotient.lift_mk] using eC a
  have hu : IsUnit (q (headW c i)) := qw.symm ▸ isUnit_one
  let point := IsLocalization.Away.lift (S := FirstAdjacentOpen c i) (g := q) (headW c i) hu
  exact ⟨point,
    (IsLocalization.Away.lift_eq (S := FirstAdjacentOpen c i) (g := q) (headW c i) hu
      (headW c i)).trans qw,
    (IsLocalization.Away.lift_eq (S := FirstAdjacentOpen c i) (g := q) (headW c i) hu
      (headScalar c i (headPv c i))).trans ((qsc (headPv c i)).trans hp)⟩

end Actual

#print axioms actual_adjacent_overlap
#print axioms actual_adjacent_overlap_inverse_exact
#print axioms adjacent_overlap_old_scalar
#print axioms adjacent_overlap_inverse_old_scalar
#print axioms adjacent_overlap_w
#print axioms adjacent_overlap_inverse_p
#print axioms adjacent_overlap_inverse_q
#print axioms adjacent_point_off_product

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
