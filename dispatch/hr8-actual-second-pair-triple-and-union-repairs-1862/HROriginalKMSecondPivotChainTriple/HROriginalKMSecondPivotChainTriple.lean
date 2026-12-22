import HROriginalKMSecondPivotPair
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Native nonadjacent intersection in three consecutive original pivot attachments

The old r/s pair uses its actual reciprocal localization. Attach the t
chart by the original s/t localization in the shared middle chart. The
r/t overlap in this attached scheme is the two original overlaps pulled
over that very middle chart, by actual pullback pasting. The later
coordinate read identifies that pullback by the union of the slot sets.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotChainTriple

open W4Universal UniversalResidual HROriginalSecondPivotSpec HROriginalSecondPivotPair

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]
variable (r s t : Fin 5) (hrs : r ≤ s) (hst : s ≤ t)

attribute [local instance] pairLeft_open pairRight_open includeChart_open

def leftIntoPair : Spec (.of (EAt K r)) ⟶ pairGlued K r s hrs :=
  includeChart (pairLeft K r s hrs) (pairRight K r s) false

def middleIntoPair : Spec (.of (EAt K s)) ⟶ pairGlued K r s hrs :=
  includeChart (pairLeft K r s hrs) (pairRight K r s) true

abbrev newToPrevious :
    Spec (.of (CommonRing K s t)) ⟶ pairGlued K r s hrs :=
  pairLeft K s t hst ≫ middleIntoPair K r s hrs

private instance : IsOpenImmersion (middleIntoPair K r s hrs) :=
  includeChart_open _ _ true

abbrev tripleGlued : Scheme.{u} := glued (newToPrevious K r s t hrs hst) (pairRight K s t)

def previousIntoTriple : pairGlued K r s hrs ⟶ tripleGlued K r s t hrs hst :=
  includeChart (newToPrevious K r s t hrs hst) (pairRight K s t) false

def lastIntoTriple : Spec (.of (EAt K t)) ⟶ tripleGlued K r s t hrs hst :=
  includeChart (newToPrevious K r s t hrs hst) (pairRight K s t) true

private theorem same_old_v :
    newToPrevious K r s t hrs hst ≫ pairToOldV K r s hrs = pairRight K s t ≫ pivotToV K t := by
  rw [newToPrevious, Category.assoc]
  change pairLeft K s t hst ≫
    (includeChart (pairLeft K r s hrs) (pairRight K r s) true ≫ pairToOldV K r s hrs) = _
  rw [pair_right_reads_old_v]
  exact pair_legs_same_old_v K s t hst

def tripleToOldV : tripleGlued K r s t hrs hst ⟶ Spec (.of (OldVChart K)) :=
  descend (newToPrevious K r s t hrs hst) (pairRight K s t)
    (pairToOldV K r s hrs) (pivotToV K t) (same_old_v K r s t hrs hst)

theorem triple_last_reads_old_v :
    lastIntoTriple K r s t hrs hst ≫ tripleToOldV K r s t hrs hst = pivotToV K t :=
  descend_right _ _ _ _ _

abbrev tripleCommon : Scheme.{u} := pullback (pairRight K r s) (pairLeft K s t hst)

abbrev tripleCommonLeft : tripleCommon K r s t hst ⟶ Spec (.of (EAt K r)) :=
  pullback.fst (pairRight K r s) (pairLeft K s t hst) ≫ pairLeft K r s hrs

abbrev tripleCommonRight : tripleCommon K r s t hst ⟶ Spec (.of (EAt K t)) :=
  pullback.snd (pairRight K r s) (pairLeft K s t hst) ≫ pairRight K s t

theorem nonadjacent_actual_triple_intersection :
    IsPullback (tripleCommonLeft K r s t hrs hst) (tripleCommonRight K r s t hst)
      (leftIntoPair K r s hrs ≫ previousIntoTriple K r s t hrs hst) (lastIntoTriple K r s t hrs hst) := by
  have hTop := (IsPullback.of_hasPullback (pairRight K r s) (pairLeft K s t hst)).paste_horiz
    (pair_actual_intersection K r s hrs)
  have hBottom : IsPullback (newToPrevious K r s t hrs hst) (pairRight K s t)
      (previousIntoTriple K r s t hrs hst) (lastIntoTriple K r s t hrs hst) :=
    exact_intersection _ _
  exact (hTop.flip.paste_horiz hBottom.flip).flip

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotChainTriple

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotChainTriple

#print axioms triple_last_reads_old_v
#print axioms nonadjacent_actual_triple_intersection
