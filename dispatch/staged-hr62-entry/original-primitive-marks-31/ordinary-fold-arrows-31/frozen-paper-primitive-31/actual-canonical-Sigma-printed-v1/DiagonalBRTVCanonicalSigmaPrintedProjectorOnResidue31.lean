import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedNaturality31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedResidueProjector31

/-! The same printed E11 through the actual literal Sigma and the
actual folded PV iso, not a different idempotent on the same labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
local notation "Pₚ" => (frozenPrintedPrimitiveMF31 A)
local notation "K₀" => (point A.normalized.chart.hb)
local notation "Cₚ" => (rawFrozenPrintedPartCoh31 e)
local notation "Cₖ" => (rawFrozenPrintedWholeCoh31 e)
local notation "Eₚ" => ((Source.presentation A e).entryCok (Z2.fold Pₚ))
local notation "Eₖ" => ((Source.presentation A e).entryCok (Z2.fold K₀))
local notation "Sϟ" => (actualSYReferenceSingularity31 k (R:=R))
set_option maxHeartbeats 1350000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000

theorem canonicalSigmaPrintedProjector_natural31 (nz : A.potential ≠ 0) :
    (Sϟ).model.dg.comp (zero_add (0:ℤ))
        ((Sϟ).coh.fromMap (M:=Cₖ) (N:=Eₖ) ((Source.presentation A e).isoCok K₀).toLinearMap)
        ((Sϟ).coh.fromMap (M:=Cₖ) (N:=Cₖ) (frozenPrintedP0ProjR31 e)) =
      (Sϟ).model.dg.comp (zero_add (0:ℤ)) (canonicalSigmaPrintedProjector31 e nz)
        ((Sϟ).coh.fromMap (M:=Cₖ) (N:=Eₖ) ((Source.presentation A e).isoCok K₀).toLinearMap) := by
  let Q := canonicalPrintedRefQ31 k R
  let i := printedIncOrdinaryArrow31 e
  let p := printedRetOrdinaryArrow31 e
  let z := printedProjOrdinaryArrow31 e
  let uP : (Q.obj ⟨Cₚ⟩) ⟶ (Q.obj ⟨Eₚ⟩) :=
    (Sϟ).coh.fromMap (M:=Cₚ) (N:=Eₚ) ((Source.presentation A e).isoCok Pₚ).toLinearMap
  let uK : (Q.obj ⟨Cₖ⟩) ⟶ (Q.obj ⟨Eₖ⟩) :=
    (Sϟ).coh.fromMap (M:=Cₖ) (N:=Eₖ) ((Source.presentation A e).isoCok K₀).toLinearMap
  let si : (Q.obj ⟨Eₚ⟩) ⟶ (Q.obj ⟨Eₖ⟩) := canonicalSigmaPrintedInc31 e nz
  let sp : (Q.obj ⟨Eₖ⟩) ⟶ (Q.obj ⟨Eₚ⟩) := canonicalSigmaPrintedRet31 e nz
  let sz : (Q.obj ⟨Eₖ⟩) ⟶ (Q.obj ⟨Eₖ⟩) := canonicalSigmaPrintedProjector31 e nz
  change Q.map z ≫ uK = uK ≫ sz
  have hi : Q.map i ≫ uK = uP ≫ si := canonicalSigmaPrintedInc_natural31 e nz
  have hp : Q.map p ≫ uP = uK ≫ sp := canonicalSigmaPrintedRet_natural31 e nz
  have hZ : z = p ≫ i := frozenPrintedP0ProjR31_comp e
  have hs : sz = sp ≫ si := canonicalSigmaPrintedProjector_read31 e nz
  calc
    _ = (Q.map p ≫ Q.map i) ≫ uK := by rw [hZ, Q.map_comp]
    _ = Q.map p ≫ (Q.map i ≫ uK) := Category.assoc _ _ _
    _ = (Q.map p ≫ uP) ≫ si := by rw [hi, ← Category.assoc]
    _ = uK ≫ sz := by rw [hp, Category.assoc, ← hs]

theorem canonicalSigmaPrintedProjectorOnResidue31 (nz : A.potential ≠ 0) :
    canonicalPrintedResidueToP031 e nz ≫ canonicalPrintedP0IntoResidue31 e nz =
      (actualSYReferenceFoldedPVIso31 k (Source.presentation A e)
        A.normalized.chart.h A.normalized.chart.hb (A.preserves_nonzero nz)).inv ≫
        (canonicalSigmaPrintedProjector31 e nz ≫
          (actualSYReferenceFoldedPVIso31 k (Source.presentation A e)
            A.normalized.chart.h A.normalized.chart.hb (A.preserves_nonzero nz)).hom) := by
  let Q := canonicalPrintedRefQ31 k R
  let c := (Q.mapIso (foldedPVCoherentIso31 k (Source.presentation A e) A.normalized.chart.hb).symm)
  let a := actualSYReferenceFoldedPVIso31 k (Source.presentation A e)
    A.normalized.chart.h A.normalized.chart.hb (A.preserves_nonzero nz)
  let z := Q.map (printedProjOrdinaryArrow31 e)
  let sz : (Q.obj ⟨Eₖ⟩) ⟶ (Q.obj ⟨Eₖ⟩) := canonicalSigmaPrintedProjector31 e nz
  have h : z ≫ c.hom = c.hom ≫ sz := canonicalSigmaPrintedProjector_natural31 e nz
  have hc : c.inv ≫ (z ≫ c.hom) = sz := by
    rw [h, ← Category.assoc, c.inv_hom_id, Category.id_comp]
  calc
    _ = (canonicalPrintedWholeResidueIso31 e nz).inv ≫
        (z ≫ (canonicalPrintedWholeResidueIso31 e nz).hom) :=
      canonicalPrintedResidueProjector_read31 e nz
    _ = a.inv ≫ ((c.inv ≫ (z ≫ c.hom)) ≫ a.hom) := by
      change (a.inv ≫ c.inv) ≫ (z ≫ (c.hom ≫ a.hom)) = _
      simp only [Category.assoc]
    _ = _ := by rw [hc]

#print axioms canonicalSigmaPrintedProjector_natural31
#print axioms canonicalSigmaPrintedProjectorOnResidue31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
