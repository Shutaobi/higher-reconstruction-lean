import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneScalar31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneClassRead31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneUnique31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneAdditive31

/-! The original read gives a linear map on the existing native cycles;
its values are independent of any witness selected to define it. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

private def actualFibreCoextendDegreeOneCycleReadValue31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (h₀ : Function.Exact ι (J.d 0))
    (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1)) : R :=
  Classical.choose (actualFibreCoextendDegreeOneRead_exists_of_nativeCycle31 s J ι h₀ h₁ z)

private theorem actualFibreCoextendDegreeOneCycleReadValue_spec31 (s : Fibre k R F)
    (J : Cochain.{u,u} S) (ι : S →ₗ[S] J.X 0) (h₀ : Function.Exact ι (J.d 0))
    (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1)) :
    actualFibreCoextendDegreeOneRead31 s J ι z.val
      (actualFibreCoextendDegreeOneCycleReadValue31 s J ι h₀ h₁ z) :=
  Classical.choose_spec (actualFibreCoextendDegreeOneRead_exists_of_nativeCycle31 s J ι h₀ h₁ z)

def actualFibreCoextendDegreeOneCycleReadLinear31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (hι : Function.Injective ι) (h₀ : Function.Exact ι (J.d 0))
    (h₁ : Function.Exact (J.d 0) (J.d (0+1))) :
    DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1) →ₗ[R] R where
  toFun := actualFibreCoextendDegreeOneCycleReadValue31 s J ι h₀ h₁
  map_add' z w := actualFibreCoextendDegreeOneRead_unique31 s J ι hι h₀
    (actualFibreCoextendDegreeOneCycleReadValue_spec31 s J ι h₀ h₁ (z+w))
    (actualFibreCoextendDegreeOneRead_add31 s J ι
      (actualFibreCoextendDegreeOneCycleReadValue_spec31 s J ι h₀ h₁ z)
      (actualFibreCoextendDegreeOneCycleReadValue_spec31 s J ι h₀ h₁ w))
  map_smul' t z := actualFibreCoextendDegreeOneRead_unique31 s J ι hι h₀
    (actualFibreCoextendDegreeOneCycleReadValue_spec31 s J ι h₀ h₁ (t • z))
    (actualFibreCoextendDegreeOneRead_smul31 s J ι t (z := z.val)
      (actualFibreCoextendDegreeOneCycleReadValue_spec31 s J ι h₀ h₁ z))

theorem actualFibreCoextendDegreeOneCycleReadLinear_spec31 (s : Fibre k R F)
    (J : Cochain.{u,u} S) (ι : S →ₗ[S] J.X 0) (hι : Function.Injective ι)
    (h₀ : Function.Exact ι (J.d 0)) (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s J) (0+1)) :
    actualFibreCoextendDegreeOneRead31 s J ι z.val
      (actualFibreCoextendDegreeOneCycleReadLinear31 s J ι hι h₀ h₁ z) :=
  actualFibreCoextendDegreeOneCycleReadValue_spec31 s J ι h₀ h₁ z

#print axioms actualFibreCoextendDegreeOneCycleReadLinear31
#print axioms actualFibreCoextendDegreeOneCycleReadLinear_spec31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
