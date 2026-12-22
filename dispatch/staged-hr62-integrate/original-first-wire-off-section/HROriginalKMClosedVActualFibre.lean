import HROriginalKMClosedVIdeal
import HROriginalKMQuotientAlongSurjection

/-! The actual completed closed fibre on every V pivot, with its
nilpotents, is the displayed principal hypersurface. The equivalence
reads the exact original old p/q and v in the same chart tensor. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open UniversalResidual HROriginalSecondChartOriginalSurface HROriginalChartFieldFibre
open HROriginalKMClosedWireOrigin HROriginalKMClosedVPolynomial
open HigherReconstruction.HROriginalKMQuotientAlongSurjection
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (r : Fin 5)

abbrev ClosedVHypersurface := ClosedVPivotPoly K ⧸
  Ideal.span {closedVPrincipalEquation r (closedVp K) (closedVq K)}

def closedVHypersurfaceRead : ClosedVPivotPoly K →+* ClosedVHypersurface K r :=
  Ideal.Quotient.mk _

private theorem closedV_oldChart_ker_le :
    RingHom.ker (closedVPivotSpecialize K r) ≤ originalClosedChartFibreIdeal (originalPivotSurfaceScalar K r) := by
  rw [closedVPivotSpecialize_ker]
  exact closedVRootIdeal_le_original K r

def closedVActualFibreEquiv :
    originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c) ≃+*
      ClosedVHypersurface K r :=
  ((originalClosedChartFibre_quotientEquiv c (originalPivotSurfaceScalar K r) i hi).symm.trans
    (quotientAlongSurjection (closedVPivotSpecialize K r) (closedVPivotSpecialize_surjective K r)
      (originalClosedChartFibreIdeal (originalPivotSurfaceScalar K r)) (closedV_oldChart_ker_le K r))).trans
      (Ideal.quotEquivOfEq (closedVImage_eq_principal K r))

theorem closedVActualFibreEquiv_read (x : EAt K r) :
    closedVActualFibreEquiv K c i hi r
      (originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c) x) =
    closedVHypersurfaceRead K r (closedVPivotSpecialize K r x) := by
  rw [← originalClosedChartFibre_quotientEquiv_mk c (originalPivotSurfaceScalar K r) i hi x]
  change (Ideal.quotEquivOfEq (closedVImage_eq_principal K r))
    (quotientAlongSurjection (closedVPivotSpecialize K r) (closedVPivotSpecialize_surjective K r)
      (originalClosedChartFibreIdeal (originalPivotSurfaceScalar K r)) (closedV_oldChart_ker_le K r)
      ((originalClosedChartFibre_quotientEquiv c (originalPivotSurfaceScalar K r) i hi).symm
        ((originalClosedChartFibre_quotientEquiv c (originalPivotSurfaceScalar K r) i hi)
          (Ideal.Quotient.mk _ x)))) = _
  rw [RingEquiv.symm_apply_apply, quotientAlongSurjection_mk]
  rfl

#print axioms closedVActualFibreEquiv
#print axioms closedVActualFibreEquiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
