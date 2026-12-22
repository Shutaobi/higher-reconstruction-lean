import HigherReconstruction.DiagonalBRTVCWFirstYStalkHZero
import HigherReconstruction.DiagonalBRTVSYStalkFoldFirstTheta

/-! The actual first Yoneda H⁰ class of the designated PV map is
nonzero before stabilization. Its same, fixed stage-zero image in the
singular Hom window is precisely the already verified FoldPV class.
The latter is not claimed nonzero and no second localization follows. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedFullFirstY
open CategoryTheory
open DiagonalTower (Chain)
open DiagonalClasses (H cls)
open StalkBounded (object)
open FirstYStalkHZero (hZeroEquiv hZeroEquiv_theta)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

/-- Stability-stage zero, with the actual first cohomology group as
source, on the same two original native stalks. -/
def stageZeroH0 (M N : Coh R) :
    H (BoundedFirstY.cochain k (object M) (object N)) 0 →
      H (GenericLimitHZero.cochainWindow k M N) 0 :=
  fun a => SelectedFirstTheta.stageZeroClass k (hZeroEquiv k M N a)

theorem stageZeroH0_on_chain (f : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    stageZeroH0 k M N (BoundedFirstY.thetaClass k (A:=object M) (B:=object N) f) =
      StalkComplex.thetaClass k f := by
  rw [stageZeroH0, hZeroEquiv_theta, SelectedFirstTheta.stageZeroClass_on_chain]

variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "C₀" => s.cokernel (point hb)
local notation "K₀" => Coh.residue R

theorem selected_HZero_nonzero :
    BoundedFirstY.thetaClass k (A:=object C₀) (B:=object K₀)
      (SelectedFirstLocalization.selectedArrow s h hb) ≠ 0 := by
  intro hz
  have hc : hZeroEquiv k C₀ K₀ (BoundedFirstY.thetaClass k (A:=object C₀) (B:=object K₀)
      (SelectedFirstLocalization.selectedArrow s h hb)) = hZeroEquiv k C₀ K₀ 0 :=
    congrArg (fun z => hZeroEquiv k C₀ K₀ z) hz
  rw [hZeroEquiv_theta, map_zero] at hc
  exact SelectedFirstTheta.selectedTheta_nonzero k s h hb
    (congrArg (fun a : FirstTheta.Closed k C₀ K₀ => a.val) hc)

theorem selected_HZero_window :
    stageZeroH0 k C₀ K₀ (BoundedFirstY.thetaClass k (A:=object C₀) (B:=object K₀)
      (SelectedFirstLocalization.selectedArrow s h hb)) =
        cls (GenericLimitHZero.cochainWindow k C₀ K₀) 0 (FoldPV.foldedCycle s h hb) := by
  rw [stageZeroH0, hZeroEquiv_theta]
  exact FoldFirstTheta.selected_theta_stageZero_fold s h hb

#print axioms stageZeroH0_on_chain
#print axioms selected_HZero_nonzero
#print axioms selected_HZero_window
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedFullFirstY
end
