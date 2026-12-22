import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31
import HigherReconstruction.DiagonalBRTVLiteralShiftCoh31

/-! Descend the original odd block of one literal closed arrow through
F times the original odd term. This is the exact middle of the signed
Coker suspension, not a chosen free module or a map obtained by lifting. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2

universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {f : A}
variable (φ : k →+* A) {Q T : Label f}
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 150000

def literalClosedOddFreeShiftMapP21 (a : (literal φ f).dg.ZMap Q T 0) :
    Factor.literalShiftFree31 Q.down →ₗ[A] Factor.literalShiftFree31 T.down :=
  let o := literalZeroBlock31 φ a.val (-1);
  (LinearMap.range (Factor.literalShiftScalar31 Q.down)).mapQ
    (LinearMap.range (Factor.literalShiftScalar31 T.down)) o (by
      rintro _ ⟨z,rfl⟩
      refine ⟨o z,?_⟩
      change f • (o z) = o (f • z)
      exact (map_smul o f z).symm)

#print axioms literalClosedOddFreeShiftMapP21
end HigherReconstruction.PointRecovery.Morita.Z2

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}

def literalClosedOddFreeShiftMapR21
    (a : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0) :
    (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.literalShiftFreeCoh31 T.down).M :=
  s.descendMap (Factor.literalShiftFree_killed31 Q.down) (Factor.literalShiftFree_killed31 T.down)
    (literalClosedOddFreeShiftMapP21 (algebraMap k (P k I)) a)

theorem literalClosedOddFreeShiftMapR_mk21
    (a : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)
    (z : Q.down.size.part (P k I) (-1)) :
    literalClosedOddFreeShiftMapR21 s a
        ((LinearMap.range (Factor.literalShiftScalar31 Q.down)).mkQ z) =
      (LinearMap.range (Factor.literalShiftScalar31 T.down)).mkQ
        (literalZeroBlock31 (algebraMap k (P k I)) a.val (-1) z) := rfl

#print axioms literalClosedOddFreeShiftMapR21
#print axioms literalClosedOddFreeShiftMapR_mk21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
