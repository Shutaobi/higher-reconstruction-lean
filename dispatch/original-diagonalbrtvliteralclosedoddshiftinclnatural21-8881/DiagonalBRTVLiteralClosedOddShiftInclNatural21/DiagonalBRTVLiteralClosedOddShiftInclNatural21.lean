import HigherReconstruction.DiagonalBRTVLiteralClosedOddFreeShiftMap21

/-! The left square of the original signed row under the same closed
arrow. On the actual even quotient representatives it is precisely the
other parity block of the original matrix commutation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2

universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {f : A}
variable (φ : k →+* A) {Q T : Label f}
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 150000

theorem literalClosedOddBlock_dZero21
    (a : (literal φ f).dg.ZMap Q T 0) (z : Q.down.size.part A 0) :
    literalZeroBlock31 φ a.val (-1) (Q.down.d₀ z) =
      T.down.d₀ (literalZeroBlock31 φ a.val 0 z) := by
  apply Subtype.ext
  change (raw φ a.val).mulVec (Q.down.D.mulVec z.val) =
    T.down.D.mulVec ((raw φ a.val).mulVec z.val)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,literalClosed_commutes31 φ a]

#print axioms literalClosedOddBlock_dZero21
end HigherReconstruction.PointRecovery.Morita.Z2

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))

theorem literalSignedShiftIncl_closedOddMap_natural21
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) (x : (s.entryCok Q.down).M) :
    literalClosedOddFreeShiftMapR21 s a (literalShiftInclR31 s Q.down x) =
      literalShiftInclR31 s T.down (s.onLiteralClosedCoker31 a x) := by
  obtain ⟨z,rfl⟩ := (LinearMap.range Q.down.d₁).mkQ_surjective x
  let e := literalZeroBlock31 φ₀ a.val 0
  let o := literalZeroBlock31 φ₀ a.val (-1)
  let mQ := (LinearMap.range (Factor.literalShiftScalar31 Q.down)).mkQ
  let mT := (LinearMap.range (Factor.literalShiftScalar31 T.down)).mkQ
  have hQ : literalShiftInclR31 s Q.down ((LinearMap.range Q.down.d₁).mkQ z) =
      mQ (Q.down.d₀ z) :=
    (literalShiftInclR_read31 s Q.down _).trans (Factor.literalShiftIncl_mk31 Q.down z)
  have hT : literalShiftInclR31 s T.down ((LinearMap.range T.down.d₁).mkQ (e z)) =
      mT (T.down.d₀ (e z)) :=
    (literalShiftInclR_read31 s T.down _).trans (Factor.literalShiftIncl_mk31 T.down (e z))
  calc
    _ = literalClosedOddFreeShiftMapR21 s a (mQ (Q.down.d₀ z)) :=
      congrArg (literalClosedOddFreeShiftMapR21 s a) hQ
    _ = mT (o (Q.down.d₀ z)) := literalClosedOddFreeShiftMapR_mk21 s a (Q.down.d₀ z)
    _ = mT (T.down.d₀ (e z)) := congrArg mT (literalClosedOddBlock_dZero21 φ₀ a z)
    _ = literalShiftInclR31 s T.down ((LinearMap.range T.down.d₁).mkQ (e z)) := hT.symm
    _ = _ := congrArg (literalShiftInclR31 s T.down) (onLiteralClosedCoker_mk31 s a z).symm

#print axioms literalSignedShiftIncl_closedOddMap_natural21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
