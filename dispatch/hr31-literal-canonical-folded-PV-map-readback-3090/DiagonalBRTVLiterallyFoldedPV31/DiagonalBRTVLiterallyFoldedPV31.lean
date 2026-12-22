import HigherReconstruction.DiagonalBRTVEntryCok
import HigherReconstruction.DiagonalBRTVPV

/-! The actual PV (2.19) map on the literal parity-folded matrix entry.
PV b_i is Lean X i; PV a_i is Lean b i. There is no singularity
comparison, enhancement choice, or presumed inverse in this file. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
open Axis.MatrixBar.FirstJet
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
set_option maxHeartbeats 1150000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem isoCok_folded_mk31 (s : Fibre k R F) (V : Probe (P k I) (curvature F))
    (x : V.obj.part 0) :
    s.isoCok V ((LinearMap.range (Fold.d₁ V)).mkQ x) =
      (LinearMap.range (Z2.fold V).d₁).mkQ ((Z2.foldMatch V).even x) := by
  change Z2.equivalentCok V ((LinearMap.range (Fold.d₁ V)).mkQ x) =
    (LinearMap.range (Z2.fold V).d₁).mkQ ((Z2.foldMatch V).even x)
  rfl

theorem isoCok_folded_symm_mk31 (s : Fibre k R F) (V : Probe (P k I) (curvature F))
    (x : (Z2.fold V).size.part (P k I) 0) :
    (s.isoCok V).symm ((LinearMap.range (Z2.fold V).d₁).mkQ x) =
      (LinearMap.range (Fold.d₁ V)).mkQ ((Z2.foldMatch V).even.symm x) := by
  apply (s.isoCok V).injective
  rw [LinearEquiv.apply_symm_apply, s.isoCok_folded_mk31, LinearEquiv.apply_symm_apply]

section Point
variable [Fintype I] [IsLocalRing R] {b : I → P k I}
  (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

theorem foldedPointDeltaOne_read31 (x : (point hb).obj.part (-1)) :
    (Z2.fold (point hb)).d₁ ((Z2.foldMatch (point hb)).odd x) =
      (Z2.foldMatch (point hb)).even (Fold.d₁ (point hb) x) :=
  ((Z2.foldMatch (point hb)).left x).symm

def foldedPVEntryArrow31 :
    (s.entryCok (Z2.fold (point hb))).M →ₗ[R] (Coh.residue R).M :=
  (s.comparison h hb).comp (s.isoCok (point hb)).symm.toLinearMap

theorem foldedPVEntryArrow_mk31 (x : (Z2.fold (point hb)).size.part (P k I) 0) :
    s.foldedPVEntryArrow31 h hb ((LinearMap.range (Z2.fold (point hb)).d₁).mkQ x) =
      (show (Coh.residue R).M from Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
        (s.π ((aug (((Z2.foldMatch (point hb)).even.symm x).val)) 0))) := by
  change s.comparison h hb ((s.isoCok (point hb)).symm
    ((LinearMap.range (Z2.fold (point hb)).d₁).mkQ x)) = _
  calc
    _ = s.comparison h hb ((LinearMap.range (Fold.d₁ (point hb))).mkQ
        ((Z2.foldMatch (point hb)).even.symm x)) :=
      congrArg (s.comparison h hb) (s.isoCok_folded_symm_mk31 (point hb) x)
    _ = _ := s.comparison_mk h hb ((Z2.foldMatch (point hb)).even.symm x)

theorem foldedPVEntryArrow_comp_iso31 :
    (s.foldedPVEntryArrow31 h hb).comp (s.isoCok (point hb)).toLinearMap =
      s.comparison h hb := by
  ext x
  change s.comparison h hb ((s.isoCok (point hb)).symm (s.isoCok (point hb) x)) =
    s.comparison h hb x
  rw [LinearEquiv.symm_apply_apply]

theorem foldedPVEntry_projection_comp31 (S : Singularity k R) :
    S.model.dg.comp (zero_add (0:ℤ))
      (S.coh.fromMap (M:=s.entryCok (Z2.fold (point hb))) (N:=Coh.residue R)
        (s.foldedPVEntryArrow31 h hb))
      (S.coh.fromMap (M:=s.cokernel (point hb)) (N:=s.entryCok (Z2.fold (point hb)))
        (s.isoCok (point hb)).toLinearMap) =
    S.coh.fromMap (M:=s.cokernel (point hb)) (N:=Coh.residue R) (s.comparison h hb) := by
  rw [← S.coh.mul, s.foldedPVEntryArrow_comp_iso31]

#print axioms isoCok_folded_mk31
#print axioms isoCok_folded_symm_mk31
#print axioms foldedPointDeltaOne_read31
#print axioms foldedPVEntryArrow31
#print axioms foldedPVEntryArrow_mk31
#print axioms foldedPVEntryArrow_comp_iso31
#print axioms foldedPVEntry_projection_comp31
end Point
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
