import HROriginalKMClosedVNilEndPolynomial
import HROriginalKMActualClosedVNilAnnihilator
import HROriginalKMClosedVActualPolynomialRead

/-! Actual transport of the endpoint fact along the already
kernel-checked original annihilator. This uses e·1=0 directly
and never elaborates an equivalence between large quotient types. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open HROriginalKMClosedVSpecialization HROriginalKMClosedVPolynomial
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedVNilEndpointRing (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

theorem closedVNilEndActual_gen (r : Fin 5) (hr : r=0 ∨ r=4) :
    (originalClosedVNilGenerator K c i hi r : ClosedVField K c i hi r) = 0 := by
  let w : ClosedVPivotPoly K →+* ClosedVField K c i hi r := closedVActualPolynomialRead K c i hi r
  exact @closedVNilEndGeneric (ClosedVField K c i hi r) (closedVNilEndpointRing K c i hi r)
    (originalClosedVNilGenerator K c i hi r) (w 1)
    ((originalClosedV_nil_ann_iff K c i hi r (1 : ClosedVPivotPoly K)).mpr (closedVNilEndAnnOne K r hr))
    w.map_one

#print axioms closedVNilEndActual_gen
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
