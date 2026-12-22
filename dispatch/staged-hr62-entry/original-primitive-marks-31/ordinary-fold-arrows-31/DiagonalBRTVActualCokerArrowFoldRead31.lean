import HigherReconstruction.DiagonalBRTVActualCokerArrowDecomposition31
import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermPsi31

/-! Both checked ψ parity blocks of this very lifted arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery.Morita DiagonalTower BoundedCoh
open SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
local notation "ℒ" => (Z2.literal (algebraMap k (P k I)) F).dg

/-- The actual lift of f has exactly the two strict folded blocks
of that same literal x, without choosing an H⁰ representative first. -/
theorem literalActualCokerArrowLift31_fold (a : Affine F)
    (f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    (twoTermPsiChart31 T).toLinearMap.comp (twoTermPsiMap31 (s.literalActualCokerArrowLift31 a f)) =
      (twoTermLiteralParityMap31 (s.literalActualCokerArrowLift31 a f)).comp
        (twoTermPsiChart31 Q).toLinearMap :=
  twoTermPsiMap31_read_linear (s.literalActualCokerArrowLift31 a f)

#print axioms literalActualCokerArrowLift31_fold
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
