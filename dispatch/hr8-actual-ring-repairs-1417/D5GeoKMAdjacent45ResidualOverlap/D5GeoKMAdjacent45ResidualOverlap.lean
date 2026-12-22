import D5GeoKMAdjacent34ResidualOverlap
import D5GeoKMLastPivotRelators

/-! Actual fourth/fifth pivot localization map before global atlas realization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
universe u
variable {K : Type u} [Field K] (c : K) (i : {z : K // z ^ 2 = -1})

-- Use the existing canonical quotient structures and semiring self-actions.
-- Ore-localized addition otherwise searches for these through the deep quotient.
local instance a45FourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance a45FourthSelfModule : Module (FourthPivot c i) (FourthPivot c i) :=
  @Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))
local instance a45FourthSelfAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (a45FourthSelfModule c i).toDistribMulAction
local instance a45FifthRing : CommRing (FifthPivot c i) :=
  Ideal.Quotient.commRing (fifthPivotIdeal c i)
local instance a45FifthSelfModule : Module (FifthPivot c i) (FifthPivot c i) :=
  @Semiring.toModule (FifthPivot c i) (Ideal.Quotient.semiring (fifthPivotIdeal c i))
local instance a45FifthSelfAction : DistribMulAction (FifthPivot c i) (FifthPivot c i) :=
  (a45FifthSelfModule c i).toDistribMulAction

abbrev FourthNextOpen := Localization.Away (fourthPivotQ c i)
def a45Open4 : FourthPivot c i →+* FourthNextOpen c i := algebraMap _ _
def a45Open5 : FifthPivot c i →+* FifthPreviousOpen c i := algebraMap _ _
def a45Scalar5 : VChart c i →+* FifthPivot c i :=
  (Ideal.Quotient.mk (fifthPivotIdeal c i)).comp Polynomial.C
def a45Coeff4 : VChart c i →+* FourthNextOpen c i :=
  (a45Open4 c i).comp (fourthPivotScalar c i)
def a45Coeff5 : VChart c i →+* FifthPreviousOpen c i :=
  (a45Open5 c i).comp (a45Scalar5 c i)

private abbrev a45L4 : VChart c i := headFactor c i 3
private abbrev a45L5 : VChart c i := fourthTail c i
private abbrev a45M4 : VChart c i :=
  ((2 * headFactor c i 0) * headFactor c i 1) * headFactor c i 2

def a45P4 : FourthNextOpen c i := a45Open4 c i (fourthPivotP c i)
def a45Q4 : FourthNextOpen c i := a45Open4 c i (fourthPivotQ c i)
def a45P5 : FifthPreviousOpen c i := a45Open5 c i (fifthPivotP c i)
def a45Inv4 : FourthNextOpen c i :=
  IsLocalization.Away.invSelf (S := FourthNextOpen c i) (fourthPivotQ c i)
def a45Inv5 : FifthPreviousOpen c i :=
  IsLocalization.Away.invSelf (S := FifthPreviousOpen c i) (fifthPivotP c i)
private theorem a45Unit4 : a45Q4 c i * a45Inv4 c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := FourthNextOpen c i) (fourthPivotQ c i)
private theorem a45Unit5 : a45P5 c i * a45Inv5 c i = 1 :=
  IsLocalization.Away.mul_invSelf (S := FifthPreviousOpen c i) (fifthPivotP c i)

private theorem a45FourthLocal :
    a45P4 c i * a45Q4 c i = a45Coeff4 c i (a45L4 c i) ∧
      a45Coeff4 c i (headYPrime c i) = a45Q4 c i * a45Coeff4 c i (a45L5 c i) ∧
      a45Coeff4 c i (headXPrime c i) + a45Coeff4 c i (a45M4 c i) * a45P4 c i = 0 := by
  have hp : fourthPivotP c i * fourthPivotQ c i = fourthPivotScalar c i (a45L4 c i) := by
    apply sub_eq_zero.mp
    change fourthPivotMk c i (MvPolynomial.X false) * fourthPivotMk c i (MvPolynomial.X true) -
      fourthPivotMk c i (MvPolynomial.C (headFactor c i 3)) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hy : fourthPivotScalar c i (headYPrime c i) =
      fourthPivotQ c i * fourthPivotScalar c i (a45L5 c i) := by
    apply sub_eq_zero.mp
    change fourthPivotMk c i (MvPolynomial.C (headYPrime c i)) -
      fourthPivotMk c i (MvPolynomial.X true) * fourthPivotMk c i (MvPolynomial.C (fourthTail c i)) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hx : fourthPivotScalar c i (headXPrime c i) +
      fourthPivotScalar c i (a45M4 c i) * fourthPivotP c i = 0 := by
    change fourthPivotMk c i (MvPolynomial.C (headXPrime c i)) +
      fourthPivotMk c i (MvPolynomial.C ((((2 * headFactor c i 0) * headFactor c i 1)) *
        headFactor c i 2)) * fourthPivotMk c i (MvPolynomial.X false) = 0
    rw [← map_mul, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [(a45Open4 c i).map_mul] using congrArg (a45Open4 c i) hp
  · simpa only [(a45Open4 c i).map_mul] using congrArg (a45Open4 c i) hy
  · simpa only [(a45Open4 c i).map_add, (a45Open4 c i).map_mul, (a45Open4 c i).map_zero]
      using congrArg (a45Open4 c i) hx

private theorem a45FifthLocal :
    a45P5 c i * a45Coeff5 c i (headYPrime c i) = a45Coeff5 c i (a45L5 c i) ∧
      a45Coeff5 c i (headXPrime c i) +
        (a45Coeff5 c i (a45M4 c i) * a45Coeff5 c i (a45L4 c i)) * a45P5 c i = 0 := by
  have hpy : fifthPivotP c i * a45Scalar5 c i (headYPrime c i) = a45Scalar5 c i (a45L5 c i) := by
    apply sub_eq_zero.mp
    change Ideal.Quotient.mk (fifthPivotIdeal c i) Polynomial.X *
      Ideal.Quotient.mk (fifthPivotIdeal c i) (Polynomial.C (headYPrime c i)) -
        Ideal.Quotient.mk (fifthPivotIdeal c i) (Polynomial.C (headFactor c i 4)) = 0
    rw [← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hx : a45Scalar5 c i (headXPrime c i) +
      a45Scalar5 c i (a45M4 c i * a45L4 c i) * fifthPivotP c i = 0 := by
    change Ideal.Quotient.mk (fifthPivotIdeal c i) (Polynomial.C (headXPrime c i)) +
      Ideal.Quotient.mk (fifthPivotIdeal c i)
        (Polynomial.C ((((2 * headFactor c i 0) * headFactor c i 1) *
          headFactor c i 2) * headFactor c i 3)) *
        Ideal.Quotient.mk (fifthPivotIdeal c i) Polynomial.X = 0
    rw [← map_mul, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  constructor
  · simpa only [(a45Open5 c i).map_mul] using congrArg (a45Open5 c i) hpy
  · have h := congrArg (a45Open5 c i) hx
    rw [(a45Open5 c i).map_add, (a45Open5 c i).map_mul, (a45Open5 c i).map_zero] at h
    change a45Coeff5 c i (headXPrime c i) +
      a45Coeff5 c i (a45M4 c i * a45L4 c i) * a45P5 c i = 0 at h
    rw [(a45Coeff5 c i).map_mul] at h
    exact h

private def a45FwVal : Bool → FifthPreviousOpen c i
  | false => a45Coeff5 c i (a45L4 c i) * a45P5 c i
  | true => a45Inv5 c i
private def a45FwEval : MvPolynomial Bool (VChart c i) →+* FifthPreviousOpen c i :=
  MvPolynomial.eval₂Hom (a45Coeff5 c i) (a45FwVal c i)
private theorem a45FwEval_C (a : VChart c i) :
    a45FwEval c i (MvPolynomial.C a) = a45Coeff5 c i a := by
  simp only [a45FwEval, MvPolynomial.eval₂Hom_C]
private theorem a45FwEval_X (j : Bool) :
    a45FwEval c i (MvPolynomial.X j) = a45FwVal c i j := by
  simp only [a45FwEval, MvPolynomial.eval₂Hom_X']
private theorem a45FwKills : fourthPivotIdeal c i ≤ RingHom.ker (a45FwEval c i) := by
  have h := lastPivot_forward_relators
    (a45Coeff5 c i (headXPrime c i)) (a45Coeff5 c i (headYPrime c i))
    (a45Coeff5 c i (a45M4 c i)) (a45Coeff5 c i (a45L4 c i)) (a45Coeff5 c i (a45L5 c i))
    (a45P5 c i) (a45Inv5 c i) (a45Unit5 c i) (a45FifthLocal c i).1 (a45FifthLocal c i).2
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · apply RingHom.mem_ker.mpr
    simp only [(a45FwEval c i).map_sub, (a45FwEval c i).map_mul,
      a45FwEval_C, a45FwEval_X, a45FwVal]
    exact sub_eq_zero.mpr h.1
  · apply RingHom.mem_ker.mpr
    simp only [(a45FwEval c i).map_sub, (a45FwEval c i).map_mul,
      a45FwEval_C, a45FwEval_X, a45FwVal]
    exact sub_eq_zero.mpr h.2.1
  · apply RingHom.mem_ker.mpr
    simp only [(a45FwEval c i).map_add, (a45FwEval c i).map_mul,
      a45FwEval_C, a45FwEval_X, a45FwVal]
    exact h.2.2

private def a45BwEval : Polynomial (VChart c i) →+* FourthNextOpen c i :=
  Polynomial.eval₂RingHom (a45Coeff4 c i) (a45Inv4 c i)
private theorem a45BwEval_C (a : VChart c i) :
    a45BwEval c i (Polynomial.C a) = a45Coeff4 c i a := by
  simp only [a45BwEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
private theorem a45BwEval_X : a45BwEval c i Polynomial.X = a45Inv4 c i := by
  simp only [a45BwEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
private theorem a45BwKills : fifthPivotIdeal c i ≤ RingHom.ker (a45BwEval c i) := by
  have h := lastPivot_reverse_relators
    (a45Coeff4 c i (headXPrime c i)) (a45Coeff4 c i (headYPrime c i))
    (a45Coeff4 c i (a45M4 c i)) (a45Coeff4 c i (a45L4 c i)) (a45Coeff4 c i (a45L5 c i))
    (a45P4 c i) (a45Q4 c i) (a45Inv4 c i)
    (a45Unit4 c i) (a45FourthLocal c i).1 (a45FourthLocal c i).2.1 (a45FourthLocal c i).2.2
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · apply RingHom.mem_ker.mpr
    simp only [(a45BwEval c i).map_sub, (a45BwEval c i).map_mul, a45BwEval_C, a45BwEval_X]
    exact sub_eq_zero.mpr h.1
  · apply RingHom.mem_ker.mpr
    simp only [(a45BwEval c i).map_add, (a45BwEval c i).map_mul, a45BwEval_C, a45BwEval_X]
    change a45Coeff4 c i (headXPrime c i) +
      a45Coeff4 c i (a45M4 c i * a45L4 c i) * a45Inv4 c i = 0
    rw [(a45Coeff4 c i).map_mul]
    exact h.2

private def a45FwQuot : FourthPivot c i →+* FifthPreviousOpen c i :=
  Ideal.Quotient.lift (fourthPivotIdeal c i) (a45FwEval c i)
    (fun _ h => RingHom.mem_ker.mp (a45FwKills c i h))
private def a45BwQuot : FifthPivot c i →+* FourthNextOpen c i :=
  Ideal.Quotient.lift (fifthPivotIdeal c i) (a45BwEval c i)
    (fun _ h => RingHom.mem_ker.mp (a45BwKills c i h))

private theorem a45FwQuot_C (a : VChart c i) :
    a45FwQuot c i (fourthPivotScalar c i a) = a45Coeff5 c i a := by
  simpa only [a45FwQuot, fourthPivotScalar, RingHom.comp_apply, fourthPivotMk, Ideal.Quotient.lift_mk]
    using a45FwEval_C c i a
private theorem a45FwQuot_P :
    a45FwQuot c i (fourthPivotP c i) = a45Coeff5 c i (a45L4 c i) * a45P5 c i := by
  simpa only [a45FwQuot, fourthPivotP, fourthPivotMk, Ideal.Quotient.lift_mk, a45FwVal]
    using a45FwEval_X c i false
private theorem a45FwQuot_Q : a45FwQuot c i (fourthPivotQ c i) = a45Inv5 c i := by
  simpa only [a45FwQuot, fourthPivotQ, fourthPivotMk, Ideal.Quotient.lift_mk, a45FwVal]
    using a45FwEval_X c i true
private theorem a45BwQuot_C (a : VChart c i) :
    a45BwQuot c i (a45Scalar5 c i a) = a45Coeff4 c i a := by
  simpa only [a45BwQuot, a45Scalar5, RingHom.comp_apply, Ideal.Quotient.lift_mk]
    using a45BwEval_C c i a
private theorem a45BwQuot_P : a45BwQuot c i (fifthPivotP c i) = a45Inv4 c i := by
  simpa only [a45BwQuot, fifthPivotP, Ideal.Quotient.lift_mk] using a45BwEval_X c i

private theorem a45FwUnit : IsUnit (a45FwQuot c i (fourthPivotQ c i)) := by
  rw [a45FwQuot_Q]
  exact isUnit_of_mul_eq_one _ (a45P5 c i) ((mul_comm _ _).trans (a45Unit5 c i))
private theorem a45BwUnit : IsUnit (a45BwQuot c i (fifthPivotP c i)) := by
  rw [a45BwQuot_P]
  exact isUnit_of_mul_eq_one _ (a45Q4 c i) ((mul_comm _ _).trans (a45Unit4 c i))

def adjacent45ForwardHom : FourthNextOpen c i →+* FifthPreviousOpen c i :=
  IsLocalization.Away.lift (S := FourthNextOpen c i) (g := a45FwQuot c i)
    (fourthPivotQ c i) (a45FwUnit c i)
def adjacent45ReverseHom : FifthPreviousOpen c i →+* FourthNextOpen c i :=
  IsLocalization.Away.lift (S := FifthPreviousOpen c i) (g := a45BwQuot c i)
    (fifthPivotP c i) (a45BwUnit c i)

private theorem a45Fw_C (a : VChart c i) :
    adjacent45ForwardHom c i (a45Coeff4 c i a) = a45Coeff5 c i a :=
  (IsLocalization.Away.lift_eq (S := FourthNextOpen c i) (g := a45FwQuot c i)
    (fourthPivotQ c i) (a45FwUnit c i) (fourthPivotScalar c i a)).trans (a45FwQuot_C c i a)
private theorem a45Fw_P :
    adjacent45ForwardHom c i (a45P4 c i) = a45Coeff5 c i (a45L4 c i) * a45P5 c i :=
  (IsLocalization.Away.lift_eq (S := FourthNextOpen c i) (g := a45FwQuot c i)
    (fourthPivotQ c i) (a45FwUnit c i) (fourthPivotP c i)).trans (a45FwQuot_P c i)
private theorem a45Fw_Q : adjacent45ForwardHom c i (a45Q4 c i) = a45Inv5 c i :=
  (IsLocalization.Away.lift_eq (S := FourthNextOpen c i) (g := a45FwQuot c i)
    (fourthPivotQ c i) (a45FwUnit c i) (fourthPivotQ c i)).trans (a45FwQuot_Q c i)
private theorem a45Bw_C (a : VChart c i) :
    adjacent45ReverseHom c i (a45Coeff5 c i a) = a45Coeff4 c i a :=
  (IsLocalization.Away.lift_eq (S := FifthPreviousOpen c i) (g := a45BwQuot c i)
    (fifthPivotP c i) (a45BwUnit c i) (a45Scalar5 c i a)).trans (a45BwQuot_C c i a)
private theorem a45Bw_P : adjacent45ReverseHom c i (a45P5 c i) = a45Inv4 c i :=
  (IsLocalization.Away.lift_eq (S := FifthPreviousOpen c i) (g := a45BwQuot c i)
    (fifthPivotP c i) (a45BwUnit c i) (fifthPivotP c i)).trans (a45BwQuot_P c i)

private theorem a45ResolveInverse {B : Type u} [CommRing B]
    (p pi q : B) (h : p * pi = 1) (hq : pi * q = 1) : q = p := by
  calc
    q = (p * pi) * q := by rw [h, one_mul]
    _ = p * (pi * q) := mul_assoc _ _ _
    _ = p := by rw [hq, mul_one]
private theorem a45Fw_I :
    adjacent45ForwardHom c i (a45Inv4 c i) = a45P5 c i := by
  have h := congrArg (adjacent45ForwardHom c i) (a45Unit4 c i)
  rw [(adjacent45ForwardHom c i).map_mul, a45Fw_Q, (adjacent45ForwardHom c i).map_one] at h
  exact a45ResolveInverse _ _ _ (a45Unit5 c i) h
private theorem a45Bw_I :
    adjacent45ReverseHom c i (a45Inv5 c i) = a45Q4 c i := by
  have h := congrArg (adjacent45ReverseHom c i) (a45Unit5 c i)
  rw [(adjacent45ReverseHom c i).map_mul, a45Bw_P, (adjacent45ReverseHom c i).map_one] at h
  exact a45ResolveInverse _ _ _ (a45Unit4 c i) h

private theorem a45BwFwId :
    (adjacent45ReverseHom c i).comp (adjacent45ForwardHom c i) = RingHom.id (FourthNextOpen c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (fourthPivotQ c i))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change adjacent45ReverseHom c i (adjacent45ForwardHom c i (a45Coeff4 c i a)) = a45Coeff4 c i a
    rw [a45Fw_C, a45Bw_C]
  · intro j
    cases j
    · change adjacent45ReverseHom c i (adjacent45ForwardHom c i (a45P4 c i)) = a45P4 c i
      rw [a45Fw_P, (adjacent45ReverseHom c i).map_mul, a45Bw_C, a45Bw_P,
        ← (a45FourthLocal c i).1, mul_assoc, a45Unit4, mul_one]
    · change adjacent45ReverseHom c i (adjacent45ForwardHom c i (a45Q4 c i)) = a45Q4 c i
      rw [a45Fw_Q, a45Bw_I]
private theorem a45FwBwId :
    (adjacent45ForwardHom c i).comp (adjacent45ReverseHom c i) =
      RingHom.id (FifthPreviousOpen c i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (fifthPivotP c i))
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change adjacent45ForwardHom c i (adjacent45ReverseHom c i (a45Coeff5 c i a)) = a45Coeff5 c i a
    rw [a45Bw_C, a45Fw_C]
  · change adjacent45ForwardHom c i (adjacent45ReverseHom c i (a45P5 c i)) = a45P5 c i
    rw [a45Bw_P, a45Fw_I]

/-- These are the literal principal opens D(q₄) and D(p₅). -/
def actual_adjacent45_overlap :=
  RingEquiv.ofRingHom (adjacent45ForwardHom c i) (adjacent45ReverseHom c i)
    (a45FwBwId c i) (a45BwFwId c i)

theorem actual_adjacent45_scalars (a : VChart c i) :
    actual_adjacent45_overlap c i (a45Coeff4 c i a) = a45Coeff5 c i a ∧
      adjacent45ReverseHom c i (a45Coeff5 c i a) = a45Coeff4 c i a :=
  ⟨a45Fw_C c i a, a45Bw_C c i a⟩

theorem actual_adjacent45_coordinates :
    actual_adjacent45_overlap c i (a45P4 c i) =
        a45Coeff5 c i (headFactor c i 3) * a45P5 c i ∧
      actual_adjacent45_overlap c i (a45Q4 c i) = a45Inv5 c i ∧
      adjacent45ReverseHom c i (a45P5 c i) = a45Inv4 c i :=
  ⟨a45Fw_P c i, a45Fw_Q c i, a45Bw_P c i⟩

theorem actual_adjacent45_inverse_coordinates :
    actual_adjacent45_overlap c i (a45Inv4 c i) = a45P5 c i ∧
      adjacent45ReverseHom c i (a45Inv5 c i) = a45Q4 c i :=
  ⟨a45Fw_I c i, a45Bw_I c i⟩

#print axioms adjacent45ForwardHom
#print axioms adjacent45ReverseHom
#print axioms actual_adjacent45_overlap
#print axioms actual_adjacent45_scalars
#print axioms actual_adjacent45_coordinates
#print axioms actual_adjacent45_inverse_coordinates

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
