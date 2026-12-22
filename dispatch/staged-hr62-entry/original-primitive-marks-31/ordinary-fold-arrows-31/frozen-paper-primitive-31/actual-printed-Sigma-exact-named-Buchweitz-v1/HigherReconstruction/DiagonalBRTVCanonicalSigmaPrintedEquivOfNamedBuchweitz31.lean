import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedEquivOfNamedMCM31
import HigherReconstruction.DiagonalBRTVActualNativeMCMStableMaps31

/-! Fully expose the named finite CW comparison and the two native
Buchweitz clauses on coherent MCM (or zero) stalks for the fixed
normalized chart. Internally supply both actual ambient presentations
and depth of the literal entry cokernels. The only base depth is
that of this very regular-local hypersurface quotient R. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
set_option maxRecDepth 4700

theorem canonicalSigmaPrintedFunctorIsEquivOfNamedBuchweitz31
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hbase : FiniteQuotient.Recognition.Periodic.Depth.AtLeast R R (Fintype.card I - 1))
    (hMCM : SecondDerivedMCMStalkCover31 R (Fintype.card I - 1))
    (hFF : SecondDerivedMCMStableMaps31 R (Fintype.card I - 1)) :
    (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence :=
  canonicalSigmaPrintedFunctorIsEquivOfNamedMCM31 e nz hCW hMCM
    (secondDerivedEntryCokStableMapsOneWay_of_mcmDepth31 (Source.presentation A e)
      (Source.regular_fibre A nz) (Fintype.card I - 1) hbase hFF)

#print axioms canonicalSigmaPrintedFunctorIsEquivOfNamedBuchweitz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
