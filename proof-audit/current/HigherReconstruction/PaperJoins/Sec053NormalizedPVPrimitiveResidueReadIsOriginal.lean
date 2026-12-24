import HigherReconstruction.DiagonalBRTVNormalization
import HigherReconstruction.DiagonalBRTVPV

/-! The normalized Koszul stabilization lands in the actual original residue
module with precisely its original scalar readout. Coordinate straightening
does not create a new residue equivalence. This is a literal computation on
the actual PV comparison, not an assertion that an arbitrary MF route or
Morita equivalence preserves a primitive summand. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open Axis.MatrixBar.FirstJet KoszulExteriorCone
variable {k I J R : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
    (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential)

/-- Both quotient-to-k marks are the same actual map from the single
residue ring R/m, not two independently chosen scalar coordinates. -/
theorem normalized_residueIso_is_original53 :
    (presentation A e).residueIso A.normalized.chart.h =
      (raw A e).residueIso (Polar.order A.order) := by
  ext z
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [Fibre.residueIso_mk, Source.augmentation]

/-- The actual normalized PV augmentation lands in R/m with the SAME
ordinary scalar read as before the split. Thus the marked cokernel comparison
uses the original residue field object and its actual scalar unit. -/
theorem normalized_PV_reads_original_marked_residue53
    {b : I → P k I} (hb : Splits A.normalized.potential b)
    (x : (point hb).obj.part 0) :
    (raw A e).residueIso (Polar.order A.order)
      ((presentation A e).comparison A.normalized.chart.h hb
        ((LinearMap.range (Fold.d₁ (point hb))).mkQ x)) =
        constantCoeff ((aug x.val) 0) := by
  rw [← normalized_residueIso_is_original53 A e]
  exact (presentation A e).closed_point A.normalized.chart.h hb x

#print axioms normalized_residueIso_is_original53
#print axioms normalized_PV_reads_original_marked_residue53
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
end
