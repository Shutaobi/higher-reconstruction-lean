import HigherReconstruction.DiagonalBRTVSYStalkFirstTheta
import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization

/-! The actual selected PV arrow in the first Chen--Wang Yoneda target
at the literal native stalks. It is nonzero here (before singular
transition); the stage-zero map into the singular window is explicit.
No nonzero assertion on its singular image is needed or made. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedFirstTheta
open CategoryTheory
open DiagonalTower (Chain)
open DiagonalClasses (H cls)
open GenericLimit (jZero)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

/-- The actual stage-zero inclusion on all first Yoneda closed rows.
There is no intervening ordinary-cohomology readback functor. -/
def stageZeroClass (a : FirstTheta.Closed k M N) :
    H (GenericLimitHZero.cochainWindow k M N) 0 :=
  cls (GenericLimitHZero.cochainWindow k M N) 0
    ⟨jZero k M N 0 a.val, LinearMap.mem_ker.mpr (by
      rw [GenericLimitHZero.stageZero_square, LinearMap.mem_ker.mp a.property, map_zero])⟩

theorem stageZeroClass_on_chain (f : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    stageZeroClass k (FirstTheta.thetaChain k f) = StalkComplex.thetaClass k f := rfl

variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

local notation "C₀" => s.cokernel (point hb)
local notation "K₀" => Coh.residue R

theorem selectedTheta_nonzero :
    (FirstTheta.thetaChain k (M:=C₀) (N:=K₀)
      (SelectedFirstLocalization.selectedArrow s h hb)).val ≠ 0 := by
  obtain ⟨x, hx⟩ := s.comparison_onto h hb ((s.residueIso h).symm 1)
  intro hz
  have hzero : s.comparison h hb x = 0 :=
    LinearMap.congr_fun hz (show stage k C₀ 0 from x)
  have hone : (s.residueIso h).symm 1 = 0 := hx.symm.trans hzero
  exact one_ne_zero ((s.residueIso h).symm.injective (hone.trans (map_zero _).symm))

theorem selectedTheta_window :
    stageZeroClass k (FirstTheta.thetaChain k (M:=C₀) (N:=K₀)
      (SelectedFirstLocalization.selectedArrow s h hb)) =
      GenericLimitHZero.selectedAugmentation k s h hb := by
  rw [stageZeroClass_on_chain]
  exact StalkComplex.selected_chain_class k s h hb

#print axioms stageZeroClass_on_chain
#print axioms selectedTheta_nonzero
#print axioms selectedTheta_window
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedFirstTheta
end
