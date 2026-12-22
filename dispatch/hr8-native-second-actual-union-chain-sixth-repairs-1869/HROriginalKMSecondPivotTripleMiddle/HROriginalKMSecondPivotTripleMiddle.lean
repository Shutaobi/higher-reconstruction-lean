import HROriginalKMSecondPivotChainTriple
import HROriginalKMSecondPivotUnion

/-!
# The nonadjacent overlap is the actual union-denominator open in the middle pivot

For r ≤ s ≤ t, the two specified reciprocal overlaps meet in the fixed
actual middle s chart. Transport the second overlap to its s-side
localizer, no different chart or ambient is substituted. The resulting
Spec of the union localization is identified with the exact native
pullback, including both original overlap projections.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotTripleMiddle

open W4Universal UniversalResidual HROriginalSecondPivotPair
open HROriginalSecondPivotChainTriple HROriginalSecondPivotUnion

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]
variable (r s t : Fin 5) (hst : s ≤ t)

attribute [local instance] pairLeft_open pairRight_open

abbrev middleUnionRing :=
  SwitchedPivot K s (changingSlots r s ∪ changingSlots s t)

private def pairSTLeftIso :
    Spec (.of (CommonRing K s t)) ≅ Spec (.of (SwitchedPivot K s (changingSlots s t))) where
  hom := Spec.map (originalSwitchedPivotTransition K s t hst).toCommRingCatIso.hom
  inv := Spec.map (originalSwitchedPivotTransition K s t hst).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

private theorem pairSTLeft_factor :
    pairLeft K s t hst =
      (pairSTLeftIso K s t hst).hom ≫ pivotOpen K s (changingSlots s t) := rfl

def middleToRS :
    Spec (.of (middleUnionRing K r s t)) ⟶ Spec (.of (CommonRing K r s)) :=
  restrictArrow K s (changingSlots r s) (changingSlots r s ∪ changingSlots s t)
    Finset.subset_union_left

def middleToST :
    Spec (.of (middleUnionRing K r s t)) ⟶ Spec (.of (CommonRing K s t)) :=
  restrictArrow K s (changingSlots s t) (changingSlots r s ∪ changingSlots s t)
    Finset.subset_union_right ≫ (pairSTLeftIso K s t hst).inv

theorem middleUnion_actual_pullback :
    IsPullback (middleToRS K r s t) (middleToST K r s t hst) (pairRight K r s) (pairLeft K s t hst) := by
  change IsPullback _ _ (pivotOpen K s (changingSlots r s)) (pairLeft K s t hst)
  rw [pairSTLeft_factor]
  refine (actual_pivot_union_pullback K s (changingSlots r s) (changingSlots s t)).of_iso
    (Iso.refl _) (Iso.refl _) (pairSTLeftIso K s t hst).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [middleToRS]
  · simp [middleToST]
  · simp
  · simp [Category.assoc]

def middleUnionIso : Spec (.of (middleUnionRing K r s t)) ≅ tripleCommon K r s t hst :=
  (middleUnion_actual_pullback K r s t hst).isoPullback

theorem middleUnionIso_reads_RS :
    (middleUnionIso K r s t hst).hom ≫ pullback.fst (pairRight K r s) (pairLeft K s t hst) =
      middleToRS K r s t :=
  (middleUnion_actual_pullback K r s t hst).isoPullback_hom_fst

theorem middleUnionIso_reads_ST :
    (middleUnionIso K r s t hst).hom ≫ pullback.snd (pairRight K r s) (pairLeft K s t hst) =
      middleToST K r s t hst :=
  (middleUnion_actual_pullback K r s t hst).isoPullback_hom_snd

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotTripleMiddle

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotTripleMiddle

#print axioms middleUnion_actual_pullback
#print axioms middleUnionIso_reads_RS
#print axioms middleUnionIso_reads_ST
