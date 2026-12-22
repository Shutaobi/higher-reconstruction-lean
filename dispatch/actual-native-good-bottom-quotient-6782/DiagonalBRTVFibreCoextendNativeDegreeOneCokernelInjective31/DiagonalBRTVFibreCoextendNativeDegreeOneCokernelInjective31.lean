import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeZeroMono31
import HigherReconstruction.DiagonalBRTVOrdinaryInjectiveSplitQuotient31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeCochainRow31
import Mathlib.Algebra.Category.ModuleCat.Injective

/-! The needed bottom term of the good shift is the actual cokernel
of degree zero in the same quotient Hom cochain. This file does not
replace the cochain or assert a resolution of the fibre. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

abbrev actualFibreQuotientHomDegreeOneCokernel31 (s : Fibre k R F) (J : Cochain.{u,u} S) :=
  (actualFibreQuotientHomCochain31 s J).X (0+1) ⧸
    LinearMap.range ((actualFibreQuotientHomCochain31 s J).d 0)

theorem actualFibreQuotientHomDegreeOneCokernel_moduleInjective31 [Fintype I]
    (s : Fibre k R F) (a : Affine F) (J : Cochain.{u,u} S) (ι : S →ₗ[S] J.X 0)
    (hι : Function.Injective ι) (h₀ : Function.Exact ι (J.d 0))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0))
    (hJ₁ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J (0+1))) :
    Module.Injective R (actualFibreQuotientHomDegreeOneCokernel31 s J) := by
  let E := actualFibreQuotientHomCochain31 s J
  have hE₀ : Module.Injective R (E.X 0) := by
    rw [Module.injective_iff_injective_object]
    exact actualFibreQuotientHomCochain_termInjective31 s J 0 hJ₀
  have hE₁ : Module.Injective R (E.X (0+1)) := by
    rw [Module.injective_iff_injective_object]
    exact actualFibreQuotientHomCochain_termInjective31 s J (0+1) hJ₁
  exact FiniteQuotient.actualOrdinaryInjectiveRangeQuotient_injective31 (E.d 0)
    (actualFibreQuotientHomCochain_zeroD_injective31 s a J ι hι h₀) hE₀ hE₁

#print axioms actualFibreQuotientHomDegreeOneCokernel_moduleInjective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
