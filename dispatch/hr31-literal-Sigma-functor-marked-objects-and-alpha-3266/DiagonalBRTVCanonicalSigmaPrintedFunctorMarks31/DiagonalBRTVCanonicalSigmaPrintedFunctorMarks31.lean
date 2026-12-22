import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedFunctor31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedArrows31

/-! The three independently audited Σ maps are literally the functor's
maps of the original closed i, p and E11 class. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000
local notation "Lₚ" => (frozenPrintedPartLabel31 A)
local notation "Lₖ" => (frozenPrintedWholeLabel31 A)
local notation "Eₚ" => (canonicalSigmaPrintedPartEntry31 e)
local notation "Eₖ" => (canonicalSigmaPrintedWholeEntry31 e)
local notation "Qϟ" => (canonicalSigmaPrintedReference31 k R)
local notation "Tₘ" => (canonicalSigmaPrintedInputTable31 A)
local notation "Cₘ" => (Table.OriginalHZeroObj31 (Tₘ))
local notation "Cϟ" => (canonicalSigmaPrintedHZeroTarget31 k R)

abbrev canonicalSigmaPrintedIncClass31 (A : Split k I D) :
    (⟨frozenPrintedPartLabel31 A⟩ :
      Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A)) ⟶
      ⟨frozenPrintedWholeLabel31 A⟩ :=
  Table.degreeZero (frozenPrintedEntryInc31 A)

abbrev canonicalSigmaPrintedRetClass31 (A : Split k I D) :
    (⟨frozenPrintedWholeLabel31 A⟩ :
      Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A)) ⟶
      ⟨frozenPrintedPartLabel31 A⟩ :=
  Table.degreeZero (frozenPrintedEntryRet31 A)

abbrev canonicalSigmaPrintedProjectorClass31 (A : Split k I D) :
    (⟨frozenPrintedWholeLabel31 A⟩ :
      Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A)) ⟶
      ⟨frozenPrintedWholeLabel31 A⟩ :=
  Table.degreeZero ((canonicalSigmaPrintedInputTable31 A).zcomp (zero_add (0:ℤ))
    (frozenPrintedEntryInc31 A) (frozenPrintedEntryRet31 A))

theorem canonicalSigmaPrintedFunctor_inc31 (nz : A.potential ≠ 0) :
    (canonicalSigmaPrintedFunctor31 e nz).map (canonicalSigmaPrintedIncClass31 A) =
      canonicalSigmaPrintedInc31 e nz := rfl

theorem canonicalSigmaPrintedFunctor_ret31 (nz : A.potential ≠ 0) :
    (canonicalSigmaPrintedFunctor31 e nz).map (canonicalSigmaPrintedRetClass31 A) =
      canonicalSigmaPrintedRet31 e nz := rfl

theorem canonicalSigmaPrintedFunctor_projector31 (nz : A.potential ≠ 0) :
    (canonicalSigmaPrintedFunctor31 e nz).map (canonicalSigmaPrintedProjectorClass31 A) =
      canonicalSigmaPrintedProjector31 e nz := rfl

#print axioms canonicalSigmaPrintedFunctor_inc31
#print axioms canonicalSigmaPrintedFunctor_ret31
#print axioms canonicalSigmaPrintedFunctor_projector31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
