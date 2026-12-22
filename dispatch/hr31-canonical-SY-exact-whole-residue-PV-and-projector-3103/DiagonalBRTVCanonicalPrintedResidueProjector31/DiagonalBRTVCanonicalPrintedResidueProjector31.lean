import HigherReconstruction.DiagonalBRTVCanonicalPrintedWholeResidueIso31

/-! The very same printed p₀ is a split summand of the marked residue
in canonical H⁰, and its projector is the conjugate of the actual
printed E11 corner. This is not an ordinary-MF comparison functor. -/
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

abbrev printedIncOrdinaryArrow31 :
    (⟨rawFrozenPrintedPartCoh31 e⟩ : OriginalCohCat31 R) ⟶ ⟨rawFrozenPrintedWholeCoh31 e⟩ :=
  frozenPrintedP0IncR31 e

abbrev printedRetOrdinaryArrow31 :
    (⟨rawFrozenPrintedWholeCoh31 e⟩ : OriginalCohCat31 R) ⟶ ⟨rawFrozenPrintedPartCoh31 e⟩ :=
  frozenPrintedP0RetR31 e

abbrev printedProjOrdinaryArrow31 :
    (⟨rawFrozenPrintedWholeCoh31 e⟩ : OriginalCohCat31 R) ⟶ ⟨rawFrozenPrintedWholeCoh31 e⟩ :=
  frozenPrintedP0ProjR31 e

def canonicalPrintedP0IntoResidue31 (nz : A.potential ≠ 0) :
    (canonicalPrintedRefQ31 k R).obj ⟨rawFrozenPrintedPartCoh31 e⟩ ⟶
      (canonicalPrintedRefQ31 k R).obj ⟨Coh.residue R⟩ :=
  (canonicalPrintedRefQ31 k R).map (printedIncOrdinaryArrow31 e) ≫
    (canonicalPrintedWholeResidueIso31 e nz).hom

def canonicalPrintedResidueToP031 (nz : A.potential ≠ 0) :
    (canonicalPrintedRefQ31 k R).obj ⟨Coh.residue R⟩ ⟶
      (canonicalPrintedRefQ31 k R).obj ⟨rawFrozenPrintedPartCoh31 e⟩ :=
  (canonicalPrintedWholeResidueIso31 e nz).inv ≫
    (canonicalPrintedRefQ31 k R).map (printedRetOrdinaryArrow31 e)

theorem canonicalPrintedP0IntoResidue_read31 (nz : A.potential ≠ 0) :
    canonicalPrintedP0IntoResidue31 e nz =
      (canonicalPrintedRefQ31 k R).map (show
        (⟨rawFrozenPrintedPartCoh31 e⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩
        from ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb).comp
          (frozenPrintedP0IncR31 e)) := by
  let Q := canonicalPrintedRefQ31 k R
  let i := printedIncOrdinaryArrow31 e
  let a : (⟨rawFrozenPrintedWholeCoh31 e⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩ :=
    (Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb
  change Q.map i ≫ (canonicalPrintedWholeResidueIso31 e nz).hom =
    Q.map (show (⟨rawFrozenPrintedPartCoh31 e⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩
      from ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb).comp
        (frozenPrintedP0IncR31 e))
  calc
    _ = Q.map i ≫ Q.map a := congrArg (fun f => Q.map i ≫ f)
      (canonicalPrintedWholeResidueIso_hom31 e nz)
    _ = Q.map (i ≫ a) := (Q.map_comp i a).symm
    _ = _ := rfl

theorem canonicalPrintedP0_retractionOnResidue31 (nz : A.potential ≠ 0) :
    canonicalPrintedP0IntoResidue31 e nz ≫ canonicalPrintedResidueToP031 e nz =
      𝟙 ((canonicalPrintedRefQ31 k R).obj ⟨rawFrozenPrintedPartCoh31 e⟩) := by
  let Q := canonicalPrintedRefQ31 k R
  let a := canonicalPrintedWholeResidueIso31 e nz
  let i := printedIncOrdinaryArrow31 e
  let p := printedRetOrdinaryArrow31 e
  change (Q.map i ≫ a.hom) ≫ (a.inv ≫ Q.map p) = 𝟙 _
  calc
    _ = Q.map i ≫ ((a.hom ≫ a.inv) ≫ Q.map p) := by simp only [Category.assoc]
    _ = Q.map i ≫ Q.map p := by rw [a.hom_inv_id, Category.id_comp]
    _ = Q.map (i ≫ p) := (Q.map_comp i p).symm
    _ = _ := by
      have h : i ≫ p = 𝟙 _ := frozenPrintedP0RetIncR31 e
      rw [h, Q.map_id]

theorem canonicalPrintedResidueProjector_read31 (nz : A.potential ≠ 0) :
    canonicalPrintedResidueToP031 e nz ≫ canonicalPrintedP0IntoResidue31 e nz =
      (canonicalPrintedWholeResidueIso31 e nz).inv ≫
        ((canonicalPrintedRefQ31 k R).map (printedProjOrdinaryArrow31 e) ≫
          (canonicalPrintedWholeResidueIso31 e nz).hom) := by
  let Q := canonicalPrintedRefQ31 k R
  let a := canonicalPrintedWholeResidueIso31 e nz
  let i := printedIncOrdinaryArrow31 e
  let p := printedRetOrdinaryArrow31 e
  let z := printedProjOrdinaryArrow31 e
  have hz : z = p ≫ i := frozenPrintedP0ProjR31_comp e
  change (a.inv ≫ Q.map p) ≫ (Q.map i ≫ a.hom) = a.inv ≫ (Q.map z ≫ a.hom)
  calc
    _ = a.inv ≫ ((Q.map p ≫ Q.map i) ≫ a.hom) := by simp only [Category.assoc]
    _ = _ := by rw [← Q.map_comp, ← hz]

#print axioms canonicalPrintedP0IntoResidue_read31
#print axioms canonicalPrintedP0_retractionOnResidue31
#print axioms canonicalPrintedResidueProjector_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
