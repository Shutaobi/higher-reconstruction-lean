import HigherReconstruction.DiagonalBRTVLiteralEvenConnecting31
import HigherReconstruction.DiagonalBRTVLiteralEvenStalkMiddleProjective31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjectionPerfect31

/-! The actual one-step connecting arrow starting at the original
entry Coker of Q is inverted by qPerf, on the same two stalks. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralEvenConnectingOut_perfect31 :
    (perfectCone31 R) (actualLiteralEvenConnectingOut31 s Q) :=
  actualNativeChainConeSourceProjection_perfect31
    (actualLiteralEvenStalkConeInclusion31 s Q) (actualLiteralEvenStalkMiddle_nativeProjective31 s Q)

theorem actualLiteralEvenConnecting_qPerfIsIso31 [Fintype I] (a : Affine F) :
    IsIso ((qPerf31 R).map (actualLiteralEvenConnecting31 s Q a)) := by
  let v := actualLiteralEvenConnectingConeIso31 s Q a
  let w := actualLiteralEvenConnectingOut31 s Q
  letI : IsIso ((qPerf31 R).map ((qAc R).map w)) :=
    qPerf31_inverts_native w (actualLiteralEvenConnectingOut_perfect31 s Q)
  change IsIso ((qPerf31 R).map (v.inv ≫ (qAc R).map w))
  rw [CategoryTheory.Functor.map_comp]
  infer_instance

theorem actualLiteralEvenConnecting_qPerf_read31 [Fintype I] (a : Affine F) :
    (qPerf31 R).map ((qAc R).map (actualLiteralEvenStalkConeProjection31 s Q)) ≫
      (qPerf31 R).map (actualLiteralEvenConnecting31 s Q a) =
        (qPerf31 R).map ((qAc R).map (actualLiteralEvenConnectingOut31 s Q)) := by
  rw [← CategoryTheory.Functor.map_comp, actualLiteralEvenConnecting_read31]

#print axioms actualLiteralEvenConnectingOut_perfect31
#print axioms actualLiteralEvenConnecting_qPerfIsIso31
#print axioms actualLiteralEvenConnecting_qPerf_read31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
