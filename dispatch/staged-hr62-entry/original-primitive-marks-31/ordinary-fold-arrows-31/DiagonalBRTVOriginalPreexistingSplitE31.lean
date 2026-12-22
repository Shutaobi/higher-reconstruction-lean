import HigherReconstruction.DiagonalBRTVOriginalPrimitiveOrdinarySquares31
import HigherReconstruction.DiagonalBRTVOriginalLiteralAlphaMatch31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Work on the same pre-existing marked path E with no relabelling.
Its p₀ readback and its α∘i mixed readback imply both actual split
arrow readbacks. Neither input is claimed from object matching alone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory
open FormalDiagonalHessian MvPowerSeries
open HigherReconstruction.Periodic (Cat)
open PointRecovery PointRecovery.Morita Characteristic.Upper
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I D} {e : R ≃ₐ[k] Hyp A.potential} (U : Raw A e Z K)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
local notation "T" => rawOriginalPrimitivePairTable31 U
local notation "Cₚ" => rawPrimitivePartCoh31 e
local notation "C₀" => rawPrimitiveWholeCoh31 e

theorem rawOriginalPreexistingRet_of_proj_inc31
    (E : Table.MarkedPathHZero31 (normalizedPrimitivePairTable31 A) (T))
    (h₀ : E.hom true true (Table.degreeZero (normalizedPrimitiveProjCycle31 A)) =
      U.singular.coh.fromMap (M:=C₀) (N:=C₀) (rawPrimitiveOrdinaryProj31 e))
    (hi : E.hom false true (Table.degreeZero (normalizedPrimitiveIncCycle31 A)) =
      rawOriginalOrdinaryInc31 U) :
    E.hom true false (Table.degreeZero (normalizedPrimitiveRetCycle31 A)) =
      rawOriginalOrdinaryRet31 U := by
  let X : Table.OriginalHZeroObj31 (T) := ⟨false⟩
  let Y : Table.OriginalHZeroObj31 (T) := ⟨true⟩
  let i : X ⟶ Y := rawOriginalOrdinaryInc31 U
  let p : Y ⟶ X := rawOriginalOrdinaryRet31 U
  let r : Y ⟶ X := E.hom true false (Table.degreeZero (normalizedPrimitiveRetCycle31 A))
  let x := normalizedPrimitiveIncCycle31 A
  let y := normalizedPrimitiveRetCycle31 A
  have hback : i ≫ p = 𝟙 X := rawOriginalOrdinaryIncRet31_back U
  have hstep := E.map_projector (Table.degreeZero x) (Table.degreeZero y)
  have hp := Table.comp_cls (L:=normalizedPrimitivePairTable31 A) (zero_add (0:ℤ)) x y
  have hp₀ :
      (T).comp (zero_add (0:ℤ)) (E.hom false true (Table.degreeZero x)) r =
        U.singular.coh.fromMap (M:=C₀) (N:=C₀) (rawPrimitiveOrdinaryProj31 e) :=
    hstep.trans ((congrArg (E.hom true true) hp).trans h₀)
  have hread : r ≫ i = p ≫ i := by
    change (T).comp (zero_add (0:ℤ)) (rawOriginalOrdinaryInc31 U) r =
      (T).comp (zero_add (0:ℤ)) (rawOriginalOrdinaryInc31 U) (rawOriginalOrdinaryRet31 U)
    rw [show E.hom false true (Table.degreeZero x) = rawOriginalOrdinaryInc31 U from hi] at hp₀
    exact hp₀.trans (rawOriginalOrdinaryProj31 U).symm
  have hy := congrArg (fun f : Y ⟶ Y => f ≫ p) hread
  simpa only [Category.assoc,hback,Category.comp_id] using hy

theorem rawOriginalPreexistingInc_of_alpha31 (nz : A.potential ≠ 0)
    (E : Table.MarkedPathHZero31 (normalizedPrimitivePairTable31 A) (T))
    (hαi : U.singular.model.dg.comp (zero_add (0:ℤ)) (selectedPVAlphaClass31 U)
        (E.hom false true (Table.degreeZero (normalizedPrimitiveIncCycle31 A))) =
      U.singular.coh.fromMap (M:=Cₚ) (N:=Coh.residue R)
        (((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb).comp
          (rawPrimitiveOrdinaryInc31 e))) :
    E.hom false true (Table.degreeZero (normalizedPrimitiveIncCycle31 A)) =
      rawOriginalOrdinaryInc31 U := by
  let X : Table.OriginalHZeroObj31 U.singular.model.dg := ⟨U.singular.coh.atModule Cₚ⟩
  let Y : Table.OriginalHZeroObj31 U.singular.model.dg := ⟨U.singular.coh.atModule C₀⟩
  let Z₀ : Table.OriginalHZeroObj31 U.singular.model.dg := ⟨U.singular.residue⟩
  let f : X ⟶ Y := E.hom false true (Table.degreeZero (normalizedPrimitiveIncCycle31 A))
  let g : X ⟶ Y := rawOriginalOrdinaryInc31 U
  let α : Y ≅ Z₀ := Table.originalHZeroMatchIso31 U.singular.model.dg
    (rawOriginalLiteralAlphaMatch31 U nz)
  have ha : α.hom = selectedPVAlphaClass31 U := rawOriginalLiteralAlphaMatch31_read U nz
  have hfg : f ≫ α.hom = g ≫ α.hom := by
    change U.singular.model.dg.comp (zero_add (0:ℤ)) α.hom f =
      U.singular.model.dg.comp (zero_add (0:ℤ)) α.hom g
    rw [ha]
    exact hαi.trans (rawOriginalPrimitiveOrdinaryAlpha31 U).symm
  exact (cancel_mono α.hom).mp hfg

theorem rawOriginalPreexistingSplit_of_proj_alpha31 (nz : A.potential ≠ 0)
    (E : Table.MarkedPathHZero31 (normalizedPrimitivePairTable31 A) (T))
    (h₀ : E.hom true true (Table.degreeZero (normalizedPrimitiveProjCycle31 A)) =
      U.singular.coh.fromMap (M:=C₀) (N:=C₀) (rawPrimitiveOrdinaryProj31 e))
    (hαi : U.singular.model.dg.comp (zero_add (0:ℤ)) (selectedPVAlphaClass31 U)
        (E.hom false true (Table.degreeZero (normalizedPrimitiveIncCycle31 A))) =
      U.singular.coh.fromMap (M:=Cₚ) (N:=Coh.residue R)
        (((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb).comp
          (rawPrimitiveOrdinaryInc31 e))) :
    RawPrimitiveOrdinaryArrowReadback31 U E := by
  have hi := rawOriginalPreexistingInc_of_alpha31 U nz E hαi
  exact ⟨hi,rawOriginalPreexistingRet_of_proj_inc31 U E h₀ hi⟩

#print axioms rawOriginalPreexistingRet_of_proj_inc31
#print axioms rawOriginalPreexistingInc_of_alpha31
#print axioms rawOriginalPreexistingSplit_of_proj_alpha31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
