import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneUnique31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneBoundary31

/-! For the original augmentation and same π, an actual read vanishes
exactly on the original R-cochain boundaries in degree one. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreCoextendDegreeOneRead_eq_zero_iff31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (hι : Function.Injective ι) (h₀ : Function.Exact ι (J.d 0))
    {z : actualFibreCoextendRestricted31 s (ModuleCat.of S (J.X (0+1)))} {r : R}
    (h : actualFibreCoextendDegreeOneRead31 s J ι z r) :
    r = 0 ↔ actualFibreCoextendDegreeOneBoundary31 s J z := by
  constructor
  · intro hr
    cases hr
    exact actualFibreCoextendDegreeOneBoundary_of_zero_read31 s J ι h₀ h
  · intro hb
    exact actualFibreCoextendDegreeOneRead_unique31 s J ι hι h₀ h
      (actualFibreCoextendDegreeOneRead_zero_of_boundary31 s J ι hb)

#print axioms actualFibreCoextendDegreeOneRead_eq_zero_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
