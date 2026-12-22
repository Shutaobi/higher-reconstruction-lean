import HROriginalKMSecondPivotSpec
import HROriginalKMTwoChartMap
import D5GeoKMOriginalResidualCanonicalPivotTransition

/-!
# Native gluing of two specified original second v pivots over the same old v

The common object uses the genuine switched denominator of the original
projective frames. The two chart legs and the projection to the original
old-v base are the literal Spec maps of those verified ratio and
coefficient arrows. Gluing computes the actual scheme intersection for
this pair, independently of a global five-panel cocycle certificate.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotPair

open W4Universal UniversalResidual HROriginalSecondPivotSpec

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]
variable (r s : Fin 5) (hrs : r ≤ s)

abbrev CommonRing := SwitchedPivot K s (changingSlots r s)

private def pairIso :
    Spec (.of (CommonRing K r s)) ≅ Spec (.of (SwitchedPivot K r (changingSlots r s))) where
  hom := Spec.map (originalSwitchedPivotTransition K r s hrs).toCommRingCatIso.hom
  inv := Spec.map (originalSwitchedPivotTransition K r s hrs).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

def pairLeft : Spec (.of (CommonRing K r s)) ⟶ Spec (.of (EAt K r)) :=
  (pairIso K r s hrs).hom ≫ Spec.map (CommRingCat.ofHom (openSwitchedPivot K r (changingSlots r s)))

def pairRight : Spec (.of (CommonRing K r s)) ⟶ Spec (.of (EAt K s)) :=
  Spec.map (CommRingCat.ofHom (openSwitchedPivot K s (changingSlots r s)))

theorem pairLeft_open : IsOpenImmersion (pairLeft K r s hrs) := by
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (openSwitchedPivot K r (changingSlots r s)))) :=
    IsOpenImmersion.of_isLocalization (S := SwitchedPivot K r (changingSlots r s))
      (pivotSwitchDenominator K r (changingSlots r s))
  unfold pairLeft
  infer_instance

omit [CharZero K] in
theorem pairRight_open : IsOpenImmersion (pairRight K r s) :=
  IsOpenImmersion.of_isLocalization (S := SwitchedPivot K s (changingSlots r s))
    (pivotSwitchDenominator K s (changingSlots r s))

theorem pair_legs_same_old_v :
    pairLeft K r s hrs ≫ pivotToV K r = pairRight K r s ≫ pivotToV K s := by
  have h : CommRingCat.ofHom (oldToResidual K r) ≫
      CommRingCat.ofHom (openSwitchedPivot K r (changingSlots r s)) ≫
      (originalSwitchedPivotTransition K r s hrs).toCommRingCatIso.hom =
      CommRingCat.ofHom (oldToResidual K s) ≫ CommRingCat.ofHom (openSwitchedPivot K s (changingSlots r s)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact originalSwitchedPivotTransition_old K r s hrs a
  simp only [pairLeft, pairRight, pairIso, pivotToV, ← Spec.map_comp, h]

attribute [local instance] pairLeft_open pairRight_open

abbrev pairGlued : Scheme.{u} := glued (pairLeft K r s hrs) (pairRight K r s)

def pairToOldV : pairGlued K r s hrs ⟶ Spec (.of (OldVChart K)) :=
  descend (pairLeft K r s hrs) (pairRight K r s) (pivotToV K r) (pivotToV K s) (pair_legs_same_old_v K r s hrs)

theorem pair_actual_intersection :
    IsPullback (pairLeft K r s hrs) (pairRight K r s)
      (includeChart (pairLeft K r s hrs) (pairRight K r s) false)
      (includeChart (pairLeft K r s hrs) (pairRight K r s) true) :=
  exact_intersection _ _

theorem pair_left_reads_old_v :
    includeChart (pairLeft K r s hrs) (pairRight K r s) false ≫ pairToOldV K r s hrs =
      pivotToV K r := descend_left _ _ _ _ _

theorem pair_right_reads_old_v :
    includeChart (pairLeft K r s hrs) (pairRight K r s) true ≫ pairToOldV K r s hrs =
      pivotToV K s := descend_right _ _ _ _ _

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotPair

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotPair

#print axioms pairLeft_open
#print axioms pairRight_open
#print axioms pair_legs_same_old_v
#print axioms pair_actual_intersection
#print axioms pair_left_reads_old_v
#print axioms pair_right_reads_old_v
