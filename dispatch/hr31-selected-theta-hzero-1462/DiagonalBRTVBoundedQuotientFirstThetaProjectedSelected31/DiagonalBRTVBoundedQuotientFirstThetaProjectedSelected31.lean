import HigherReconstruction.DiagonalBRTVBoundedQuotientFirstThetaProjectionH031
import HigherReconstruction.DiagonalBRTVSYStalkFoldFirstTheta

/-!
The literal selected PV arrow and its verified Fold factorization
under the canonical first-Yoneda H-zero projection. The target is the
given projection's H-zero; this does not descend the projection
through the second singular localization or choose target cycles.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
open SYStalk
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
variable {F : P k I} {b : I → P k I}
variable (S : Singularity k R) (s : Fibre k R F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

local notation "C₀" => s.cokernel (point hb)
local notation "E₀" => s.entryCok (Z2.fold (point hb))
local notation "K₀" => Coh.residue R

theorem firstThetaProject_selected31 :
    firstThetaProjectH031 (M:=C₀) (N:=K₀) S.coh
        (FirstTheta.thetaChain k (M:=C₀) (N:=K₀) (SelectedFirstLocalization.selectedArrow s h hb)) =
      S.coh.fromMap (M:=C₀) (N:=K₀) (s.comparison h hb) :=
  firstThetaProject_chain31 (M:=C₀) (N:=K₀) S.coh (SelectedFirstLocalization.selectedArrow s h hb)

theorem firstThetaProject_selectedFold31 :
    firstThetaProjectH031 (M:=C₀) (N:=K₀) S.coh
        (FirstTheta.thetaChain k (M:=C₀) (N:=K₀) (SelectedFirstLocalization.selectedArrow s h hb)) =
      S.model.dg.comp (zero_add (0:ℤ))
        (S.coh.fromMap (M:=E₀) (N:=K₀) (FoldPV.entryAug s h hb))
        (S.coh.fromMap (M:=C₀) (N:=E₀) (s.isoCok (point hb)).toLinearMap) := by
  let a : FirstTheta.Closed k C₀ E₀ :=
    FirstTheta.thetaChain k (M:=C₀) (N:=E₀) (FoldFirstTheta.foldArrow s hb)
  let b : FirstTheta.Closed k E₀ K₀ :=
    FirstTheta.thetaChain k (M:=E₀) (N:=K₀) (FoldFirstTheta.entryArrow s h hb)
  have hsrc : FirstTheta.thetaChain k (M:=C₀) (N:=K₀)
      (SelectedFirstLocalization.selectedArrow s h hb) = FirstTheta.composition k a b :=
    FoldFirstTheta.selected_theta_through_fold s h hb
  have ha : firstThetaProjectH031 (M:=C₀) (N:=E₀) S.coh a =
      S.coh.fromMap (M:=C₀) (N:=E₀) (s.isoCok (point hb)).toLinearMap :=
    firstThetaProject_chain31 (M:=C₀) (N:=E₀) S.coh (FoldFirstTheta.foldArrow s hb)
  have hb' : firstThetaProjectH031 (M:=E₀) (N:=K₀) S.coh b =
      S.coh.fromMap (M:=E₀) (N:=K₀) (FoldPV.entryAug s h hb) :=
    firstThetaProject_chain31 (M:=E₀) (N:=K₀) S.coh (FoldFirstTheta.entryArrow s h hb)
  calc
    _ = firstThetaProjectH031 (M:=C₀) (N:=K₀) S.coh (FirstTheta.composition k a b) :=
      congrArg (fun x : FirstTheta.Closed k C₀ K₀ => firstThetaProjectH031 (M:=C₀) (N:=K₀) S.coh x)
        hsrc
    _ = S.model.dg.comp (zero_add (0:ℤ))
        (firstThetaProjectH031 (M:=E₀) (N:=K₀) S.coh b)
        (firstThetaProjectH031 (M:=C₀) (N:=E₀) S.coh a) :=
      firstThetaProject_comp31 S.coh a b
    _ = _ := congrArg₂ (S.model.dg.comp (zero_add (0:ℤ))) hb' ha

#print axioms firstThetaProject_selected31
#print axioms firstThetaProject_selectedFold31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
