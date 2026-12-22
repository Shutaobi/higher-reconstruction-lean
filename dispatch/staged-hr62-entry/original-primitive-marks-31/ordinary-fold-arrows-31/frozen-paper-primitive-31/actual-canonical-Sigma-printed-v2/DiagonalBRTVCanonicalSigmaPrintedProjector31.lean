import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedInc31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedRet31

/-! The original printed `i∘p` class, its actual Σ image, and its
composition readback. No dg functor is inferred from the H⁰ functor. -/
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

def canonicalSigmaPrintedProjector31 (_nz : A.potential ≠ 0) :
    (Qϟ).model.dg.Hom ((Qϟ).coh.atModule Eₖ) ((Qϟ).coh.atModule Eₖ) 0 :=
  actualSYReferenceLiteralCokerHom31 k (Source.presentation A e)
    (Q:=Lₖ) (T:=Lₖ)
    (Table.degreeZero ((Tₘ).zcomp (zero_add (0:ℤ)) (frozenPrintedEntryInc31 A)
      (frozenPrintedEntryRet31 A)))

theorem canonicalSigmaPrintedProjector_read31 (nz : A.potential ≠ 0) :
    canonicalSigmaPrintedProjector31 e nz =
      (Qϟ).model.dg.comp (zero_add (0:ℤ))
        (canonicalSigmaPrintedInc31 e nz) (canonicalSigmaPrintedRet31 e nz) := by
  let i : (Tₘ).ZMap Lₚ Lₖ 0 := frozenPrintedEntryInc31 A
  let p : (Tₘ).ZMap Lₖ Lₚ 0 := frozenPrintedEntryRet31 A
  have h := ((Tₘ).comp_cls (zero_add (0:ℤ)) i p).symm
  let s := Source.presentation A e
  exact (congrArg (actualSYReferenceLiteralCokerHom31 k s (Q:=Lₖ) (T:=Lₖ)) h).trans
    (actualSYReferenceLiteralCokerHom_comp31 k s (Q:=Lₖ) (T:=Lₚ) (W:=Lₖ)
      (Source.regular_fibre A nz) (Table.degreeZero i) (Table.degreeZero p))

#print axioms canonicalSigmaPrintedProjector31
#print axioms canonicalSigmaPrintedProjector_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
