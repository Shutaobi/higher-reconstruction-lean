import HigherReconstruction.DiagonalBRTVLiteralSignedSuspensionPostcompose31
import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31
import HigherReconstruction.DiagonalBRTVLiteralSuspendPart31

/-! Shift a genuine closed degree-zero arrow using the original signed
degree ±1 identity cycles. Its underlying matrix does not change;
its new even block is the original odd block on the literal coordinates. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2

universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {f : A}
variable (φ : k →+* A) {Q T : Label f}
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 150000

abbrev literalSignedSuspendLabel21 (Q : Label f) : Label f :=
  ULift.up (Factor.literalSuspendFactor31 Q.down)

def literalSignedSuspendClosedMap21 (a : (literal φ f).dg.ZMap Q T 0) :
    (literal φ f).dg.ZMap (literalSignedSuspendLabel21 Q) (literalSignedSuspendLabel21 T) 0 :=
  literalPostcomposeSignedSuspension31 φ T.down (literalSignedSuspendLabel21 Q)
    ((literal φ f).dg.zcomp (show (0:ℤ)+1=0+1 from rfl)
      a (literalSuspendToIdentityCycle21 φ Q.down))

theorem literalSignedSuspendClosedMap_raw21 (a : (literal φ f).dg.ZMap Q T 0) :
    raw φ (literalSignedSuspendClosedMap21 φ a).val = raw φ a.val := by
  classical
  unfold literalSignedSuspendClosedMap21
  rw [literalPostcomposeSignedSuspension_raw31]
  change raw φ ((literal φ f).dg.m (show (0:ℤ)+1=0+1 from rfl)
    a.val (literalSuspendToIdentityCycle21 φ Q.down).val) = raw φ a.val
  rw [entry_mul,literalSuspendToIdentityCycle_raw21,Matrix.mul_one]

theorem literalSignedSuspendClosedMap_readOdd21 (a : (literal φ f).dg.ZMap Q T 0)
    (z : (Factor.literalSuspendFactor31 Q.down).size.part A 0) :
    Factor.literalSuspendPart31 T.down 0 (-1) (by decide)
      (literalZeroBlock31 φ (literalSignedSuspendClosedMap21 φ a).val 0 z) =
    literalZeroBlock31 φ a.val (-1) (Factor.literalSuspendPart31 Q.down 0 (-1) (by decide) z) := by
  apply Subtype.ext
  change (raw φ (literalSignedSuspendClosedMap21 φ a).val).mulVec z.val =
    (raw φ a.val).mulVec z.val
  rw [literalSignedSuspendClosedMap_raw21]

#print axioms literalSignedSuspendClosedMap21
#print axioms literalSignedSuspendClosedMap_raw21
#print axioms literalSignedSuspendClosedMap_readOdd21
end HigherReconstruction.PointRecovery.Morita.Z2
end
