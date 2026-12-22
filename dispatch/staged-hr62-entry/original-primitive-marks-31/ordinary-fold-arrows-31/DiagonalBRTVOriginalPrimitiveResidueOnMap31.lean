import HigherReconstruction.DiagonalBRTVOriginalPrimitiveSameEta31
import HigherReconstruction.DiagonalBRTVOriginalLiteralAlphaMatch31

/-! Move the same primitive projector from the actual coker label to
the original residue label across exactly the verified literal PV
augmentation, with its actual chosen two-sided inverse. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev originalOrlovResidueH031 : Table.OriginalHZeroObj31 U.singular.model.dg :=
  ⟨U.singular.residue⟩

def originalOrlovLiteralAlphaIso31 :
    originalOrlovPrimitiveFoldObj31 U true ≅ originalOrlovResidueH031 U :=
  Table.originalHZeroMatchIso31 U.singular.model.dg (rawOriginalLiteralAlphaMatch31 U nz)

theorem originalOrlovLiteralAlphaIso31_hom :
    (originalOrlovLiteralAlphaIso31 U nz).hom = originalOrlovPrimitiveAlpha31 U :=
  rawOriginalLiteralAlphaMatch31_read U nz

abbrev originalOrlovPrimitiveFoldProjectorMap31 :
    originalOrlovPrimitiveFoldObj31 U true ⟶ originalOrlovPrimitiveFoldObj31 U true :=
  U.singular.coh.fromMap (M:=rawPrimitiveWholeCoh31 e) (N:=rawPrimitiveWholeCoh31 e)
    (rawPrimitiveOrdinaryProj31 e)

def originalOrlovResidueProjectorMap31 :
    originalOrlovResidueH031 U ⟶ originalOrlovResidueH031 U :=
  (originalOrlovLiteralAlphaIso31 U nz).inv ≫ originalOrlovPrimitiveFoldProjectorMap31 U ≫
    (originalOrlovLiteralAlphaIso31 U nz).hom

def originalOrlovResidueEta31 (N : OriginalOrlovPrimitiveEntryNormalization31 U nz) :
    (originalOrlovOnFoldH031 U nz).obj (originalOrlovPrimitiveH0Label31 A true) ≅ originalOrlovResidueH031 U :=
  (originalOrlovPrimitiveFoldEta31 U nz N true).trans (originalOrlovLiteralAlphaIso31 U nz)

/-- The same marked p₀ is transported through the literal final alpha.
The right hand side is not an unrelated chosen residue projector. -/
theorem originalOrlovPrimitiveResidueProjector31 (N : OriginalOrlovPrimitiveEntryNormalization31 U nz) :
    originalOrlovPrimitiveMap31 U nz (Table.degreeZero (normalizedPrimitiveProjCycle31 A)) ≫
      (originalOrlovResidueEta31 U nz N).hom =
      (originalOrlovResidueEta31 U nz N).hom ≫ originalOrlovResidueProjectorMap31 U nz := by
  let p := originalOrlovPrimitiveMap31 U nz (Table.degreeZero (normalizedPrimitiveProjCycle31 A))
  let η := (originalOrlovPrimitiveFoldEta31 U nz N true).hom
  let α := originalOrlovLiteralAlphaIso31 U nz
  let q := originalOrlovPrimitiveFoldProjectorMap31 U
  have h : p ≫ η = η ≫ q := originalOrlovPrimitiveFoldProjector31 U nz N
  change p ≫ (η ≫ α.hom) = (η ≫ α.hom) ≫ (α.inv ≫ q ≫ α.hom)
  calc
    _ = (p ≫ η) ≫ α.hom := (Category.assoc _ _ _).symm
    _ = (η ≫ q) ≫ α.hom := congrArg (fun g => g ≫ α.hom) h
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem originalOrlovResidueProjector_idempotent31 :
    originalOrlovResidueProjectorMap31 U nz ≫ originalOrlovResidueProjectorMap31 U nz =
      originalOrlovResidueProjectorMap31 U nz := by
  let α := originalOrlovLiteralAlphaIso31 U nz
  let q := originalOrlovPrimitiveFoldProjectorMap31 U
  let i : originalOrlovPrimitiveFoldObj31 U false ⟶ originalOrlovPrimitiveFoldObj31 U true :=
    rawOriginalOrdinaryInc31 U
  let p : originalOrlovPrimitiveFoldObj31 U true ⟶ originalOrlovPrimitiveFoldObj31 U false :=
    rawOriginalOrdinaryRet31 U
  have hq : p ≫ i = q := rawOriginalOrdinaryProj31 U
  have hi : i ≫ p = 𝟙 (originalOrlovPrimitiveFoldObj31 U false) := rawOriginalOrdinaryIncRet31_back U
  have hqq : q ≫ q = q := by
    rw [← hq,Category.assoc, ← Category.assoc i p i,hi,Category.id_comp]
  change (α.inv ≫ q ≫ α.hom) ≫ (α.inv ≫ q ≫ α.hom) = α.inv ≫ q ≫ α.hom
  calc
    _ = α.inv ≫ ((q ≫ q) ≫ α.hom) := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [hqq]

#print axioms originalOrlovLiteralAlphaIso31
#print axioms originalOrlovLiteralAlphaIso31_hom
#print axioms originalOrlovPrimitiveResidueProjector31
#print axioms originalOrlovResidueProjector_idempotent31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
