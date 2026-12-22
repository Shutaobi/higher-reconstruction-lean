import HigherReconstruction.DiagonalCohomology
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneBoundary31

/-! This uses the frozen DiagonalClasses quotient on the actual R-Hom
cochain. Its boundary predicate and projection are not reconstructed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreCoextendDegreeOneBoundary_iff_native31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (z : (actualFibreQuotientHomCochain31 s J).X (0+1)) :
    actualFibreCoextendDegreeOneBoundary31 s J z ↔
      z ∈ DiagonalEnriched.boundaries (actualFibreQuotientHomCochain31 s J) (0+1) :=
  (DiagonalEnriched.boundary_at (D := actualFibreQuotientHomCochain31 s J) (n := 0) z).symm

theorem actualFibreCoextendDegreeOneNativeCls_eq_iff_boundary31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (z w : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1)) :
    DiagonalClasses.cls (actualFibreQuotientHomCochain31 s J) (0+1) z =
        DiagonalClasses.cls (actualFibreQuotientHomCochain31 s J) (0+1) w ↔
      actualFibreCoextendDegreeOneBoundary31 s J (z.val-w.val) :=
  (DiagonalClasses.cls_eq z w).trans
    (actualFibreCoextendDegreeOneBoundary_iff_native31 s J (z.val-w.val)).symm

theorem actualFibreCoextendDegreeOneRead_zero_of_nativeExact31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0)
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1))
    (hz : z ∈ DiagonalClasses.exacts (actualFibreQuotientHomCochain31 s J) (0+1)) :
    actualFibreCoextendDegreeOneRead31 s J ι z.val (0 : R) := by
  change z.val ∈ DiagonalEnriched.boundaries (actualFibreQuotientHomCochain31 s J) (0+1) at hz
  exact actualFibreCoextendDegreeOneRead_zero_of_boundary31 s J ι
    ((actualFibreCoextendDegreeOneBoundary_iff_native31 s J z.val).mpr hz)

theorem actualFibreCoextendDegreeOneRead_exists_of_nativeCycle31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (h₀ : Function.Exact ι (J.d 0))
    (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1)) :
    ∃ r : R, actualFibreCoextendDegreeOneRead31 s J ι z.val r := by
  let e := actualFibreQuotientHomEvalOneChain31 s J
  have hz : (actualFibreQuotientHomRestrictedCochain31 s J).d (0+1) z.val = 0 :=
    (show (actualFibreQuotientHomCochain31 s J).d (0+1) z.val = 0 from z.property)
  have he : J.d (0+1) (e.app (0+1) z.val) = 0 :=
    (e.comm (0+1) z.val).trans
      ((congrArg (e.app ((0+1)+1)) hz).trans (map_zero (e.app ((0+1)+1))))
  exact actualFibreCoextendDegreeOneRead_exists31 s J ι h₀ h₁ z.val he

#print axioms actualFibreCoextendDegreeOneBoundary_iff_native31
#print axioms actualFibreCoextendDegreeOneNativeCls_eq_iff_boundary31
#print axioms actualFibreCoextendDegreeOneRead_zero_of_nativeExact31
#print axioms actualFibreCoextendDegreeOneRead_exists_of_nativeCycle31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
