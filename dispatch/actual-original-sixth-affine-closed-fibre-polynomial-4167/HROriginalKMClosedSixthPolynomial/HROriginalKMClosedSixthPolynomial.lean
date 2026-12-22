import HROriginalKMClosedWireSideOldCharts
import HROriginalKMOriginalFieldFibreOverWire
import HROriginalKMSecondChartOriginalSurfaceRing
import Mathlib.Algebra.Category.Ring.Instances
import D5GeoKMOriginalPrincipalPairEpi

/-! The genuine sixth chart of the residue fibre is a polynomial
line. Its original Pu localization becomes trivial because Pu reads
1 in that field fibre. This uses the original old-to-fibre ring map. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedWireOrigin
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
open HROriginalFirstUWireSide HROriginalSecondChartOriginalSurface
open HigherReconstruction.D5Contact.HROriginalPrincipalPairEpi
open Polynomial (C X)
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem closedSixth_Pu_unit :
    IsUnit (closedUOldPolynomialRead K c i hi (oldUCoeff K (oldUPu K))) := by
  rw [closedUOldPolynomial_Pu]
  exact isUnit_one

def closedSixthPolynomialRead : OldUPrincipal K →+* Polynomial K :=
  IsLocalization.Away.lift (oldUCoeff K (oldUPu K)) (closedSixth_Pu_unit K c i hi)

theorem closedSixthPolynomialRead_restrict (x : OldUChart K) :
    closedSixthPolynomialRead K c i hi (oldUPrincipalRead K x) = closedUOldPolynomialRead K c i hi x :=
  IsLocalization.Away.lift_eq (oldUCoeff K (oldUPu K)) (closedSixth_Pu_unit K c i hi) x

private theorem closedSixthPolynomial_paste_sq :
    IsPushout (CommRingCat.ofHom (oldUPrincipalRead K))
      (CommRingCat.ofHom (closedUOldPolynomialRead K c i hi))
      (CommRingCat.ofHom (closedSixthPolynomialRead K c i hi))
      (𝟙 (CommRingCat.of (Polynomial K))) := by
  letI : Epi (CommRingCat.ofHom (oldUPrincipalRead K)) :=
    IsLocalization.epi (Submonoid.powers (oldUCoeff K (oldUPu K))) (OldUPrincipal K)
  refine pushoutOfEpiFactor _ _ _ ?_
  apply CommRingCat.hom_ext
  exact RingHom.ext (closedSixthPolynomialRead_restrict K c i hi)

theorem closedSixthPolynomial_isPushout :
    IsPushout (CommRingCat.ofHom (originalSixthSurfaceScalar K))
      (CommRingCat.ofHom (originalWireClosedScalar K c i hi))
      (CommRingCat.ofHom (closedSixthPolynomialRead K c i hi))
      (CommRingCat.ofHom (C : K →+* Polynomial K)) := by
  have h := (closedUOldPolynomial_isPushout K c i hi).paste_horiz (closedSixthPolynomial_paste_sq K c i hi)
  simpa only [Category.comp_id, ← CommRingCat.ofHom_comp] using h

private abbrev SixthActualClosed :=
  originalChartFieldFibreRing c (originalSixthSurfaceScalar K) i hi (residue c)

private theorem closedSixthActual_isPushout :
    IsPushout (CommRingCat.ofHom (originalSixthSurfaceScalar K))
      (CommRingCat.ofHom (originalWireClosedScalar K c i hi))
      (CommRingCat.ofHom (originalChartFieldFibre_oldWireRead c (originalSixthSurfaceScalar K) i hi (residue c)))
      (CommRingCat.ofHom (originalChartFieldFibre_scalar c (originalSixthSurfaceScalar K) i hi (residue c))) :=
  originalChartFieldFibre_isPushout_overWire c (originalSixthSurfaceScalar K) i hi (residue c)

def closedSixthActualPolynomialIso :
    CommRingCat.of (SixthActualClosed K c i hi) ≅ CommRingCat.of (Polynomial K) :=
  (closedSixthActual_isPushout K c i hi).isoIsPushout _ _ (closedSixthPolynomial_isPushout K c i hi)

theorem closedSixthActualPolynomialIso_read (x : OldUPrincipal K) :
    (closedSixthActualPolynomialIso K c i hi).hom.hom
      (originalChartFieldFibre_oldWireRead c (originalSixthSurfaceScalar K) i hi (residue c) x) =
    closedSixthPolynomialRead K c i hi x := by
  have h := (closedSixthActual_isPushout K c i hi).inl_isoIsPushout_hom _ _
    (closedSixthPolynomial_isPushout K c i hi)
  exact congrArg (fun (f : CommRingCat.of (OldUPrincipal K) ⟶ CommRingCat.of (Polynomial K)) => f.hom x) h

theorem closedSixthActualPolynomialIso_ratio :
    (closedSixthActualPolynomialIso K c i hi).hom.hom
      (originalChartFieldFibre_oldWireRead c (originalSixthSurfaceScalar K) i hi (residue c)
        (oldUPrincipalRead K (oldUCoeff K (oldUV K)))) = X := by
  rw [closedSixthActualPolynomialIso_read, closedSixthPolynomialRead_restrict, closedUOldPolynomial_ratio]

#print axioms closedSixthPolynomial_isPushout
#print axioms closedSixthActualPolynomialIso
#print axioms closedSixthActualPolynomialIso_read
#print axioms closedSixthActualPolynomialIso_ratio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedWireOrigin
