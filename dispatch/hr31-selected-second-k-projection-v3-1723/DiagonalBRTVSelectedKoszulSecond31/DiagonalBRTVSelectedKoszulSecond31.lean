import HigherReconstruction.DiagonalBRTVSelectedKoszulProjection31
import HigherReconstruction.DiagonalBRTVNativeKoszulSecondFunctor31

/-! The same literal selected arrow, first and second actual localization.
No postulate of the selected arrow being invertible before the perfect
localization and no comparison with a substituted marked target. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
open CategoryTheory BoundedCoh SYStalk.StalkBounded
open SYStalk (SelectedFirstLocalization)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem selectedKoszulAfterPerf31 (a : Affine F) :
    (nativeKoszulAfterPerf31 s).map ((qPerf31 R).map (SelectedFirstLocalization.selectedAc s h hb)) =
      (qKoszulPerf31 s).map (selectedKoszulFoldQIso31 s hb a).hom ≫
        (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (selectedKoszulEntryStrict31 s h hb)) := by
  calc
    _ = (qKoszulPerf31 s).map ((nativeKoszulDerived31 s).map
          (SelectedFirstLocalization.selectedAc s h hb)) :=
      qPerf_lift_map31 (nativeKoszulDerived31 s ⋙ qKoszulPerf31 s)
        (qKoszulPerf_inverts_native31 s) (SelectedFirstLocalization.selectedAc s h hb)
    _ = (qKoszulPerf31 s).map ((selectedKoszulFoldQIso31 s hb a).hom ≫
          (KoszulBounded31.q31 F).map (selectedKoszulEntryStrict31 s h hb)) :=
      congrArg (fun u => (qKoszulPerf31 s).map u) (selectedKoszulProjection31 s h hb a)
    _ = _ := (qKoszulPerf31 s).map_comp _ _

#print axioms selectedKoszulAfterPerf31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
