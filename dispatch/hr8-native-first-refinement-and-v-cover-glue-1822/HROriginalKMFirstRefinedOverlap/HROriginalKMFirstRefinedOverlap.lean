import HROriginalKMFirstRefinement
import Mathlib.AlgebraicGeometry.Gluing

/-!
# The true common open of the original v and sixth-base charts

The actual full reciprocal overlap is cut by the actual Pu-open of the
unprimed u chart. Native pullback pasting identifies that *specific* new
chart with the intersection in the original first wire scheme. No broader
Scheme pullback existence theorem is needed: the restricted morphism is
the original principal open.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

open HROriginalFirstWire

universe u

noncomputable section

variable (K : Type u) [Field K]

attribute [local instance] uLeg_open vLeg_open

abbrev puIntoUCut : Spec (.of (OldUPrincipal K)) ⟶ Spec (.of (FirstUProductCut K)) :=
  puIntoOldU K ≫ (uCutIso K).hom

private instance : IsOpenImmersion (puIntoUCut K) := by
  letI : IsOpenImmersion (puIntoOldU K) :=
    IsOpenImmersion.of_isLocalization (S := OldUPrincipal K) (oldUCoeff K (oldUPu K))
  exact inferInstanceAs (IsOpenImmersion (puIntoOldU K ≫ (uCutIso K).hom))

abbrev commonVPu : Scheme.{u} := pullback (uLeg K) (puIntoUCut K)

abbrev commonVPuToPu : commonVPu K ⟶ Spec (.of (OldUPrincipal K)) :=
  pullback.snd (uLeg K) (puIntoUCut K)

abbrev commonVPuToV : commonVPu K ⟶ Spec (.of (FirstVProductCut K)) :=
  pullback.fst (uLeg K) (puIntoUCut K) ≫ vLeg K

theorem commonVPu_toPu_open : IsOpenImmersion (commonVPuToPu K) := inferInstance
theorem commonVPu_toV_open : IsOpenImmersion (commonVPuToV K) := inferInstance

theorem commonVPu_actual_intersection :
    IsPullback (commonVPuToPu K) (commonVPuToV K) (puIntoWire K) (vIntoWire K) :=
  ((IsPullback.of_hasPullback (uLeg K) (puIntoUCut K)).paste_horiz
    (original_first_cartesian K).flip).flip

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstRefinement

#print axioms commonVPu_toPu_open
#print axioms commonVPu_toV_open
#print axioms commonVPu_actual_intersection
