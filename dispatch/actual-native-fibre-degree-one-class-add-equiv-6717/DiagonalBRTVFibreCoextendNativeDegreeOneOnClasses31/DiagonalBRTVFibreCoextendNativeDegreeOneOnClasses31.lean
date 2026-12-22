import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneCycleLinear31
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Use the actual native exact-cycle submodule's liftQ into the original
R. The class map reads the very same original representative equations. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

def actualFibreCoextendDegreeOneReadOnClasses31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (hι : Function.Injective ι) (h₀ : Function.Exact ι (J.d 0))
    (h₁ : Function.Exact (J.d 0) (J.d (0+1))) :
    DiagonalClasses.H (actualFibreQuotientHomCochain31 s J) (0+1) →ₗ[R] R :=
  (DiagonalClasses.exacts (actualFibreQuotientHomCochain31 s J) (0+1)).liftQ
    (actualFibreCoextendDegreeOneCycleReadLinear31 s J ι hι h₀ h₁) (by
      intro z hz
      let q := actualFibreCoextendDegreeOneCycleReadLinear31 s J ι hι h₀ h₁
      have hzq : q z = 0 := actualFibreCoextendDegreeOneRead_unique31 s J ι hι h₀
        (actualFibreCoextendDegreeOneCycleReadLinear_spec31 s J ι hι h₀ h₁ z)
        (actualFibreCoextendDegreeOneRead_zero_of_nativeExact31 s J ι z hz)
      exact (show z ∈ LinearMap.ker q ↔ q z = 0 from LinearMap.mem_ker).mpr hzq)

theorem actualFibreCoextendDegreeOneReadOnClasses_cls31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (hι : Function.Injective ι) (h₀ : Function.Exact ι (J.d 0))
    (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1)) :
    actualFibreCoextendDegreeOneReadOnClasses31 s J ι hι h₀ h₁
        (DiagonalClasses.cls (actualFibreQuotientHomCochain31 s J) (0+1) z) =
      actualFibreCoextendDegreeOneCycleReadLinear31 s J ι hι h₀ h₁ z := rfl

theorem actualFibreCoextendDegreeOneReadOnClasses_read31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (hι : Function.Injective ι) (h₀ : Function.Exact ι (J.d 0))
    (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1)) {r : R}
    (h : actualFibreCoextendDegreeOneRead31 s J ι z.val r) :
    actualFibreCoextendDegreeOneReadOnClasses31 s J ι hι h₀ h₁
        (DiagonalClasses.cls (actualFibreQuotientHomCochain31 s J) (0+1) z) = r :=
  (actualFibreCoextendDegreeOneReadOnClasses_cls31 s J ι hι h₀ h₁ z).trans
    (actualFibreCoextendDegreeOneRead_unique31 s J ι hι h₀
      (actualFibreCoextendDegreeOneCycleReadLinear_spec31 s J ι hι h₀ h₁ z) h)

#print axioms actualFibreCoextendDegreeOneReadOnClasses31
#print axioms actualFibreCoextendDegreeOneReadOnClasses_cls31
#print axioms actualFibreCoextendDegreeOneReadOnClasses_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
