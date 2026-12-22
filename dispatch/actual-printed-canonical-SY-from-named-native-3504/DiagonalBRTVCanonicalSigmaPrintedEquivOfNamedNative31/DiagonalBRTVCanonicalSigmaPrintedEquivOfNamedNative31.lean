import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedInverseImage31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSigmaEquivViaSameNativeClassicalOneWay31

/-! Specialize the proved one-way named comparison to the manuscript's
own normalized Fibre, nonzero equation, literal labels and the actual
Σ used in the chosen α/i/p marks. No new projection, Orlov, or dg
functor is defined. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31 BoundedCoh BoundedQuotient
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000
variable [IsLocalRing R]
local notation "Lₚ" => (frozenPrintedPartLabel31 A)
local notation "Lₖ" => (frozenPrintedWholeLabel31 A)
local notation "Eₚ" => (canonicalSigmaPrintedPartEntry31 e)
local notation "Eₖ" => (canonicalSigmaPrintedWholeEntry31 e)
local notation "Qϟ" => (canonicalSigmaPrintedReference31 k R)
local notation "Tₘ" => (canonicalSigmaPrintedInputTable31 A)
local notation "Cₘ" => (Table.OriginalHZeroObj31 (Tₘ))
local notation "Cϟ" => (canonicalSigmaPrintedHZeroTarget31 k R)
local notation "qϟ" => (canonicalSigmaPrintedProjection31 k R)


variable (nz : A.potential ≠ 0)

theorem canonicalSigmaPrintedFunctorIsEquivOfNamedNative31
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hObj : SecondDerivedPresentedStalkCover31 k (Source.presentation A e))
    (hMap : SecondDerivedEntryCokStableMapsOneWay31 k (Source.presentation A e)) :
    (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence :=
  actualSYReferenceSigmaIsEquivalence_of_sameNativeClassicalOneWay31 k
    (Source.presentation A e) (Source.regular_fibre A nz) hCW hObj hMap

def canonicalSigmaPrintedEquivOfNamedNative31
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hObj : SecondDerivedPresentedStalkCover31 k (Source.presentation A e))
    (hMap : SecondDerivedEntryCokStableMapsOneWay31 k (Source.presentation A e)) :
    Cₘ ≌ Cϟ :=
  letI := canonicalSigmaPrintedFunctorIsEquivOfNamedNative31 e nz hCW hObj hMap
  canonicalSigmaPrintedEquivalence31 e nz

theorem canonicalSigmaPrintedEquivOfNamedNative_functor31
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hObj : SecondDerivedPresentedStalkCover31 k (Source.presentation A e))
    (hMap : SecondDerivedEntryCokStableMapsOneWay31 k (Source.presentation A e)) :
    (canonicalSigmaPrintedEquivOfNamedNative31 e nz hCW hObj hMap).functor =
      canonicalSigmaPrintedFunctor31 e nz := rfl

#print axioms canonicalSigmaPrintedFunctorIsEquivOfNamedNative31
#print axioms canonicalSigmaPrintedEquivOfNamedNative31
#print axioms canonicalSigmaPrintedEquivOfNamedNative_functor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
