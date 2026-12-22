import HigherReconstruction.DiagonalBRTVOriginalOrlovSameRouteEta31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerFunctor31

/-! The literal normalization question, now between two concrete
functors on the exact same categories. The ordinary RHS is the already
checked original literal cokernel Hom/identity/composition operation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
open DiagonalClasses (exacts)
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
local notation "s" => Source.presentation A e
local notation "ℳ" => (ordinary A.normalized.potential).model.dg
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def originalLiteralCokerCatFunctor31 :
    Table.OriginalHZeroObj31 (ℳ) ⥤ Table.OriginalHZeroObj31 U.singular.model.dg where
  obj Q := originalOrlovEntryCohObj31 U Q.val
  map f := literalCokerHZero31 U f
  map_id Q := literalCokerHZero_one31 U nz Q.val
  map_comp f g := literalCokerHZero_comp31 U nz g f

theorem originalLiteralCokerCatFunctor31_cycle {Q T : Z2.Label A.normalized.potential}
    (x : (ℳ).ZMap Q T 0) :
    (originalLiteralCokerCatFunctor31 U nz).map
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℳ)) ⟶ ⟨T⟩ from Table.degreeZero x) =
      U.singular.coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down)
        (s.onLiteralClosedCoker31 x) :=
  literalCokerHZero_cls31 U nz x

def originalOrlovEntryNorm_of_actual_coker_natIso31
    (h : originalOrlovLiteralInverseH031 U nz ≅ originalLiteralCokerCatFunctor31 U nz) :
    OriginalOrlovEntryNormalization31 U nz where
  η Q := h.app ⟨Q⟩
  on_cycle {Q T} x := by
    let f : (⟨Q⟩ : Table.OriginalHZeroObj31 (ℳ)) ⟶ ⟨T⟩ := Table.degreeZero x
    exact (h.hom.naturality f).trans
      (congrArg (fun b => h.hom.app ⟨Q⟩ ≫ b) (originalLiteralCokerCatFunctor31_cycle U nz x))

def originalOrlovEntryNorm_actual_coker_natIso31 (N : OriginalOrlovEntryNormalization31 U nz) :
    originalOrlovLiteralInverseH031 U nz ≅ originalLiteralCokerCatFunctor31 U nz :=
  NatIso.ofComponents (fun Q => N.η Q.val) (fun {Q T} f => by
    obtain ⟨x,hx⟩ := (exacts ((ℳ).hom Q.val T.val) 0).mkQ_surjective f
    change Table.degreeZero x = f at hx
    rw [← hx, originalLiteralCokerCatFunctor31_cycle U nz]
    exact N.on_cycle x)

theorem originalOrlovEntryNorm_iff_actual_coker_natIso31 :
    Nonempty (OriginalOrlovEntryNormalization31 U nz) ↔
      Nonempty (originalOrlovLiteralInverseH031 U nz ≅ originalLiteralCokerCatFunctor31 U nz) :=
  ⟨fun ⟨N⟩ => ⟨originalOrlovEntryNorm_actual_coker_natIso31 U nz N⟩,
    fun ⟨h⟩ => ⟨originalOrlovEntryNorm_of_actual_coker_natIso31 U nz h⟩⟩

#print axioms originalLiteralCokerCatFunctor31
#print axioms originalLiteralCokerCatFunctor31_cycle
#print axioms originalOrlovEntryNorm_of_actual_coker_natIso31
#print axioms originalOrlovEntryNorm_actual_coker_natIso31
#print axioms originalOrlovEntryNorm_iff_actual_coker_natIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
