import HigherReconstruction.DiagonalBRTVLiteralOddConnecting31
import HigherReconstruction.DiagonalBRTVLiteralOddStalkMiddleProjective31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjectionPerfect31

/-! The unshifted odd connecting arrow on the same actual Cokers is
inverted by the original qPerf. The first leg is the inverse of the
given cone-quotient quasi; the signed second projection itself has a
perfect literal cone because the actual middle stalk is projective. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralOddConnectingOut_perfect31 :
    (perfectCone31 R) (actualLiteralOddConnectingOut31 s Q) :=
  actualNativeChainConeSourceProjection_perfect31
    (actualLiteralOddStalkConeInclusion31 s Q) (actualLiteralOddStalkMiddle_nativeProjective31 s Q)

theorem actualLiteralOddConnecting_qPerfIsIso31 [Fintype I] (a : Affine F) :
    IsIso ((qPerf31 R).map (actualLiteralOddConnecting31 s Q a)) := by
  let v := actualLiteralOddConnectingConeIso31 s Q a
  let w := actualLiteralOddConnectingOut31 s Q
  letI : IsIso ((qPerf31 R).map ((qAc R).map w)) :=
    qPerf31_inverts_native w (actualLiteralOddConnectingOut_perfect31 s Q)
  change IsIso ((qPerf31 R).map (v.inv ≫ (qAc R).map w))
  rw [CategoryTheory.Functor.map_comp]
  infer_instance

theorem actualLiteralOddConnecting_qPerf_read31 [Fintype I] (a : Affine F) :
    (qPerf31 R).map ((qAc R).map (actualLiteralOddStalkConeProjection31 s Q)) ≫
      (qPerf31 R).map (actualLiteralOddConnecting31 s Q a) =
        (qPerf31 R).map ((qAc R).map (actualLiteralOddConnectingOut31 s Q)) := by
  rw [← CategoryTheory.Functor.map_comp, actualLiteralOddConnecting_read31]

#print axioms actualLiteralOddConnectingOut_perfect31
#print axioms actualLiteralOddConnecting_qPerfIsIso31
#print axioms actualLiteralOddConnecting_qPerf_read31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
