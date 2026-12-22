import HigherReconstruction.DiagonalBRTVLiteralClosedOddFreeShiftMap21
import HigherReconstruction.DiagonalBRTVLiteralSignedSuspendClosedMap21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftShortExactFreeR21

/-! The signed quotient arrow from the actual odd free term intertwines
the same closed a and its literal signed suspension. Use only the given
odd representatives and the already named original Coker comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 150000

theorem literalSignedShiftQuotientR_mkOriginalOdd21 (Q : Z2.Label F)
    (z : Q.down.size.part (P k I) (-1)) :
    literalSignedShiftQuotientR21 s Q.down
        ((LinearMap.range (Factor.literalShiftScalar31 Q.down)).mkQ z) =
      (LinearMap.range (Factor.literalSuspendFactor31 Q.down).d₁).mkQ
        ((Factor.literalSuspendPart31 Q.down 0 (-1) (by decide)).symm z) := by
  let p := Factor.literalSuspendPart31 Q.down 0 (-1) (by decide)
  let c := literalSuspendCokerR31 s Q.down
  let mq := (LinearMap.range Q.down.d₀).mkQ
  let ms := (LinearMap.range (Factor.literalSuspendFactor31 Q.down).d₁).mkQ
  apply c.injective
  calc
    _ = c (c.symm (mq z)) := rfl
    _ = mq z := c.apply_symm_apply (mq z)
    _ = mq (p (p.symm z)) := congrArg mq (p.apply_symm_apply z).symm
    _ = c (ms (p.symm z)) := (literalSuspendCokerR_mk31 s Q.down (p.symm z)).symm

theorem literalSignedShiftQuotient_closedOddMap_natural21
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) (x : (s.literalShiftFreeCoh31 Q.down).M) :
    literalSignedShiftQuotientR21 s T.down (literalClosedOddFreeShiftMapR21 s a x) =
      s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a)
        (literalSignedShiftQuotientR21 s Q.down x) := by
  obtain ⟨z,rfl⟩ := (LinearMap.range (Factor.literalShiftScalar31 Q.down)).mkQ_surjective x
  let pQ := Factor.literalSuspendPart31 Q.down 0 (-1) (by decide)
  let pT := Factor.literalSuspendPart31 T.down 0 (-1) (by decide)
  let o := literalZeroBlock31 φ₀ a.val (-1)
  let aS := literalSignedSuspendClosedMap21 φ₀ a
  let eS := literalZeroBlock31 φ₀ aS.val 0
  let cT := literalSuspendCokerR31 s T.down
  have readOdd : pT (eS (pQ.symm z)) = o z :=
    (literalSignedSuspendClosedMap_readOdd21 φ₀ a (pQ.symm z)).trans
      (congrArg o (pQ.apply_symm_apply z))
  rw [literalClosedOddFreeShiftMapR_mk21 s a z,
    literalSignedShiftQuotientR_mkOriginalOdd21 s T (o z),
    literalSignedShiftQuotientR_mkOriginalOdd21 s Q z, onLiteralClosedCoker_mk31]
  apply cT.injective
  calc
    _ = (LinearMap.range T.down.d₀).mkQ (pT (pT.symm (o z))) :=
      literalSuspendCokerR_mk31 s T.down (pT.symm (o z))
    _ = (LinearMap.range T.down.d₀).mkQ (o z) :=
      congrArg ((LinearMap.range T.down.d₀).mkQ) (pT.apply_symm_apply (o z))
    _ = (LinearMap.range T.down.d₀).mkQ (pT (eS (pQ.symm z))) :=
      congrArg ((LinearMap.range T.down.d₀).mkQ) readOdd.symm
    _ = _ := (literalSuspendCokerR_mk31 s T.down (eS (pQ.symm z))).symm

#print axioms literalSignedShiftQuotientR_mkOriginalOdd21
#print axioms literalSignedShiftQuotient_closedOddMap_natural21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
