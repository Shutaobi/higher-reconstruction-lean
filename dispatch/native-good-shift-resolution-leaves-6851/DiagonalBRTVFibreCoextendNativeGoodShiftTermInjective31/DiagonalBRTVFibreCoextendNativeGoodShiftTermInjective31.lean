import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftCochain31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneCokernelInjective31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeCochainRow31

/-! Injectivity of each term of the same good shift: the original
zero term, original split bottom cokernel, or the original coextension.
No cochain above the supplied J is selected or compared. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} [Fintype I]

theorem actualFibreQuotientHomGoodShiftCochain_termInjective31 (s : Fibre k R F)
    (a : Affine F) (J : Cochain.{u,u} (P k I))
    (ι : P k I →ₗ[P k I] J.X 0) (hι : Function.Injective ι)
    (h₀ : Function.Exact ι (J.d 0))
    (hin : ∀ i : ℤ, CategoryTheory.Injective (actualAmbientModuleCatAt31 J i))
    (i : ℤ) : Module.Injective R ((actualFibreQuotientHomGoodShiftCochain31 s J).X i) := by
  cases i with
  | negSucc j =>
    change Module.Injective R (FiniteQuotient.ExtTest.actualInjectiveTowerZeroObject31 R).V
    exact FiniteQuotient.ExtTest.actualInjectiveTowerZeroObject_injective31 R
  | ofNat j =>
    cases j with
    | zero =>
      change Module.Injective R (actualFibreQuotientHomDegreeOneCokernel31 s J)
      exact actualFibreQuotientHomDegreeOneCokernel_moduleInjective31 s a J ι hι h₀
        (hin 0) (hin (0+1))
    | succ j =>
      change Module.Injective R ((actualFibreQuotientHomCochain31 s J).X (Int.ofNat (j+1)+1))
      rw [Module.injective_iff_injective_object]
      exact actualFibreQuotientHomCochain_termInjective31 s J (Int.ofNat (j+1)+1) (hin _)

#print axioms actualFibreQuotientHomGoodShiftCochain_termInjective31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
