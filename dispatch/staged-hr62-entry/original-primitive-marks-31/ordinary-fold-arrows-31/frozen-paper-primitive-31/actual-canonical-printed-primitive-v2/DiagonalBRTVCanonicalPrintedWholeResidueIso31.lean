import HigherReconstruction.DiagonalBRTVActualSYReferenceFoldedPV31
import HigherReconstruction.DiagonalBRTVFrozenPrintedP0Coker31

/-! Read the actual folded (2.19) iso back at the very same whole
point coker of the printed primitive. Only a parity coker coordinate
isomorphism is undone, not the canonical quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
set_option maxHeartbeats 1250000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000

abbrev canonicalPrintedRefQ31 (k : Type u) [Field k] (R : Type u)
    [CommRing R] [Algebra k R] :=
  OriginalCohCat31.projectionFunctor31 (actualSYReferenceSingularity31 k (R:=R))

def canonicalPrintedWholeResidueIso31 (nz : A.potential ≠ 0) :
    (canonicalPrintedRefQ31 k R).obj ⟨rawFrozenPrintedWholeCoh31 e⟩ ≅
      (canonicalPrintedRefQ31 k R).obj ⟨Coh.residue R⟩ :=
  ((canonicalPrintedRefQ31 k R).mapIso
    (foldedPVCoherentIso31 k (Source.presentation A e) A.normalized.chart.hb).symm).trans
  (actualSYReferenceFoldedPVIso31 k (Source.presentation A e)
    A.normalized.chart.h A.normalized.chart.hb (A.preserves_nonzero nz))

theorem canonicalPrintedWholeResidueIso_hom31 (nz : A.potential ≠ 0) :
    (canonicalPrintedWholeResidueIso31 e nz).hom =
      (canonicalPrintedRefQ31 k R).map (show
          (⟨rawFrozenPrintedWholeCoh31 e⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩
        from (Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb) := by
  let Q := canonicalPrintedRefQ31 k R
  let s := Source.presentation A e
  let h := A.normalized.chart.h
  let hb := A.normalized.chart.hb
  let i := foldedPVCoherentIso31 k s hb
  let a := actualSYReferenceFoldedPVIso31 k s h hb (A.preserves_nonzero nz)
  let f : (⟨s.entryCok (Z2.fold (point hb))⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩ :=
    s.foldedPVEntryArrow31 h hb
  change Q.map i.inv ≫ a.hom = Q.map (show
      (⟨rawFrozenPrintedWholeCoh31 e⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩ from s.comparison h hb)
  calc
    _ = Q.map i.inv ≫ Q.map f := congrArg (fun z => Q.map i.inv ≫ z)
      (actualSYReferenceFoldedPVIso_hom31 k s h hb (A.preserves_nonzero nz))
    _ = Q.map (i.inv ≫ f) := (Q.map_comp i.inv f).symm
    _ = _ := congrArg (fun z :
      (⟨rawFrozenPrintedWholeCoh31 e⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩ => Q.map z)
      (s.foldedPVEntryArrow_comp_iso31 h hb)

#print axioms canonicalPrintedWholeResidueIso31
#print axioms canonicalPrintedWholeResidueIso_hom31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
