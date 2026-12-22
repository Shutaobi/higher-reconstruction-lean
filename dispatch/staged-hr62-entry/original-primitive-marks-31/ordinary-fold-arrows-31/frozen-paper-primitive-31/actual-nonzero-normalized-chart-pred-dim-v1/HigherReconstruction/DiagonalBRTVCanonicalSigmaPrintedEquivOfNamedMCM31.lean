import HigherReconstruction.DiagonalBRTVNonzeroNormalizedEquationCardPred31
import HigherReconstruction.DiagonalBRTVSecondDerivedMCMStalkCoverInternalAB31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedEquivOfNamedNative31

/-! Use the genuine native Buchweitz MCM-stalk statement on the
printed chart. Both the cardinal arithmetic and the length-one
presentation are now internal and no additional AB input is needed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
set_option maxRecDepth 4700

theorem canonicalSigmaPrintedFunctorIsEquivOfNamedMCM31
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hMCM : SecondDerivedMCMStalkCover31 R (Fintype.card I - 1))
    (hMap : SecondDerivedEntryCokStableMapsOneWay31 k (Source.presentation A e)) :
    (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence :=
  canonicalSigmaPrintedFunctorIsEquivOfNamedNative31 e nz hCW
    (secondDerivedPresentedStalkCover_of_mcmDepth31 k (Source.presentation A e)
      (Source.regular_fibre A nz) (Fintype.card I - 1)
      (Source.normalizedEquationCardPred31 A nz) hMCM) hMap

#print axioms canonicalSigmaPrintedFunctorIsEquivOfNamedMCM31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
