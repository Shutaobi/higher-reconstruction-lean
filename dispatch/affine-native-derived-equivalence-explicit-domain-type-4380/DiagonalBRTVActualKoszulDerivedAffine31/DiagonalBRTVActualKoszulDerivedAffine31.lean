import HigherReconstruction.DiagonalBRTVActualKoszulDerivedEquiv31
import HigherReconstruction.DiagonalBRTVAffine
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Algebra.Ring.Basic

/-! The original affine Cartier hypotheses of the manuscript supply
the non-zero-divisor, domain and noetherian inputs to the actual
internal R/K derived comparison. No new original hFirst is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

theorem nativeKoszulDerived_isEquivalence_affine31 (a : Affine F) : (nativeKoszulDerived31 s).IsEquivalence := by
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  letI : IsDomain (P k I) := NoZeroDivisors.to_isDomain (P k I)
  have hF : F ≠ 0 := by
    intro h
    have hz : F * (0 : P k I) = F * 1 := by simp only [h,zero_mul]
    exact zero_ne_one (a.nonzerodivisor hz)
  exact nativeKoszulDerived_isEquivalence_actual31 s hF

#print axioms nativeKoszulDerived_isEquivalence_affine31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
