import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedScope31

/-! Exact canonical Σ on the original published printed entry inclusion class.
`actualSYReferenceLiteralCokerHom31` is this functor's actual map. -/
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

def canonicalSigmaPrintedInc31 (_nz : A.potential ≠ 0) :
    (Qϟ).model.dg.Hom ((Qϟ).coh.atModule Eₚ) ((Qϟ).coh.atModule Eₖ) 0 :=
  actualSYReferenceLiteralCokerHom31 k (Source.presentation A e)
    (Q:=Lₚ) (T:=Lₖ) (Table.degreeZero (frozenPrintedEntryInc31 A))

theorem canonicalSigmaPrintedInc_read31 (nz : A.potential ≠ 0) :
    canonicalSigmaPrintedInc31 e nz =
      (Qϟ).coh.fromMap (M:=Eₚ) (N:=Eₖ)
        ((Source.presentation A e).onLiteralClosedCoker31 (frozenPrintedEntryInc31 A)) :=
  actualSYReferenceLiteralCokerHom_cls31 k (Source.presentation A e)
    (Q:=Lₚ) (T:=Lₖ) (Source.regular_fibre A nz) (frozenPrintedEntryInc31 A)

#print axioms canonicalSigmaPrintedInc31
#print axioms canonicalSigmaPrintedInc_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
