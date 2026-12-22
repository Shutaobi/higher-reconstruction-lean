import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31
import HigherReconstruction.DiagonalBRTVFrozenPrintedP0FoldEntry31

/-! The stringently literal matrix i,p and i∘p on the canonical
ordinary Sigma side. No dg equivalence is inferred from this functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
local notation "F₀" => (A.normalized.potential)
local notation "Pₚ" => (frozenPrintedPrimitiveMF31 A)
local notation "K₀" => (point A.normalized.chart.hb)
local notation "Eₚ" => ((Source.presentation A e).entryCok (Z2.fold Pₚ))
local notation "Eₖ" => ((Source.presentation A e).entryCok (Z2.fold K₀))
local notation "Sϟ" => (actualSYReferenceSingularity31 k (R:=R))
set_option maxHeartbeats 1200000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000

local notation "Lₚ" => (frozenPrintedPartLabel31 A)
local notation "Lₖ" => (frozenPrintedWholeLabel31 A)
local notation "Tₘ" => ((ordinary F₀).model.dg)

def canonicalSigmaPrintedInc31 (nz : A.potential ≠ 0) :
    (Sϟ).model.dg.Hom ((Sϟ).coh.atModule Eₚ) ((Sϟ).coh.atModule Eₖ) 0 :=
  (actualSYReferenceLiteralCokerFunctor31 k (Source.presentation A e) (Source.regular_fibre A nz)).map
    (show (⟨Lₚ⟩ : Table.OriginalHZeroObj31 (Tₘ)) ⟶ ⟨Lₖ⟩
      from Table.degreeZero (frozenPrintedEntryInc31 A))

def canonicalSigmaPrintedRet31 (nz : A.potential ≠ 0) :
    (Sϟ).model.dg.Hom ((Sϟ).coh.atModule Eₖ) ((Sϟ).coh.atModule Eₚ) 0 :=
  (actualSYReferenceLiteralCokerFunctor31 k (Source.presentation A e) (Source.regular_fibre A nz)).map
    (show (⟨Lₖ⟩ : Table.OriginalHZeroObj31 (Tₘ)) ⟶ ⟨Lₚ⟩
      from Table.degreeZero (frozenPrintedEntryRet31 A))

theorem canonicalSigmaPrintedInc_read31 (nz : A.potential ≠ 0) :
    canonicalSigmaPrintedInc31 e nz =
      (Sϟ).coh.fromMap (M:=Eₚ) (N:=Eₖ)
        ((Source.presentation A e).onLiteralClosedCoker31 (frozenPrintedEntryInc31 A)) :=
  actualSYReferenceLiteralCokerFunctor_read31 k (Source.presentation A e) (Source.regular_fibre A nz)
    (frozenPrintedEntryInc31 A)

theorem canonicalSigmaPrintedRet_read31 (nz : A.potential ≠ 0) :
    canonicalSigmaPrintedRet31 e nz =
      (Sϟ).coh.fromMap (M:=Eₖ) (N:=Eₚ)
        ((Source.presentation A e).onLiteralClosedCoker31 (frozenPrintedEntryRet31 A)) :=
  actualSYReferenceLiteralCokerFunctor_read31 k (Source.presentation A e) (Source.regular_fibre A nz)
    (frozenPrintedEntryRet31 A)

def canonicalSigmaPrintedProjector31 (nz : A.potential ≠ 0) :
    (Sϟ).model.dg.Hom ((Sϟ).coh.atModule Eₖ) ((Sϟ).coh.atModule Eₖ) 0 :=
  (actualSYReferenceLiteralCokerFunctor31 k (Source.presentation A e) (Source.regular_fibre A nz)).map
    (show (⟨Lₖ⟩ : Table.OriginalHZeroObj31 (Tₘ)) ⟶ ⟨Lₖ⟩ from Table.degreeZero
      ((Tₘ).zcomp (zero_add (0:ℤ)) (frozenPrintedEntryInc31 A) (frozenPrintedEntryRet31 A)))

theorem canonicalSigmaPrintedProjector_read31 (nz : A.potential ≠ 0) :
    canonicalSigmaPrintedProjector31 e nz =
      (Sϟ).model.dg.comp (zero_add (0:ℤ)) (canonicalSigmaPrintedInc31 e nz) (canonicalSigmaPrintedRet31 e nz) := by
  let Y : Table.OriginalHZeroObj31 (Tₘ) := ⟨Lₖ⟩
  let X : Table.OriginalHZeroObj31 (Tₘ) := ⟨Lₚ⟩
  let i : X ⟶ Y := Table.degreeZero (frozenPrintedEntryInc31 A)
  let p : Y ⟶ X := Table.degreeZero (frozenPrintedEntryRet31 A)
  let Σ := actualSYReferenceLiteralCokerFunctor31 k (Source.presentation A e) (Source.regular_fibre A nz)
  have c : Table.degreeZero ((Tₘ).zcomp (zero_add (0:ℤ))
      (frozenPrintedEntryInc31 A) (frozenPrintedEntryRet31 A)) = p ≫ i :=
    ((Tₘ).comp_cls (zero_add (0:ℤ)) (frozenPrintedEntryInc31 A) (frozenPrintedEntryRet31 A)).symm
  exact (congrArg (fun f : Y ⟶ Y => Σ.map f) c).trans (Σ.map_comp p i)

#print axioms canonicalSigmaPrintedInc_read31
#print axioms canonicalSigmaPrintedRet_read31
#print axioms canonicalSigmaPrintedProjector_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
