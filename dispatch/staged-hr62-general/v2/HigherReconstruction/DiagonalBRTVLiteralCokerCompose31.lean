import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31

/-! Ordinary closed-map unit and composition of the literal cokernel
functor, over the same original fibre. -/

noncomputable section
universe u v
namespace HigherReconstruction.PointRecovery.Morita.Z2
variable {k : Type u} [Field k] {B : Type v} [CommRing B] {f : B}
variable (φ : k →+* B) {Q T W : Label f}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def literalClosedOne31 (Q : Label f) : (literal φ f).dg.ZMap Q Q 0 :=
  ⟨(literal φ f).dg.id Q,(literal φ f).dg.closed Q⟩

theorem literalClosedToCoker_one31 (Q : Label f) :
    literalClosedToCoker31 φ (literalClosedOne31 φ Q) = LinearMap.id := by
  classical
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := (LinearMap.range Q.down.d₁).mkQ_surjective y
  rw [literalClosedToCoker_mk31]
  change (LinearMap.range Q.down.d₁).mkQ
      (literalZeroBlock31 φ ((literal φ f).dg.id Q) 0 z) = (LinearMap.range Q.down.d₁).mkQ z
  apply congrArg ((LinearMap.range Q.down.d₁).mkQ)
  apply Subtype.ext
  change (raw φ ((literal φ f).dg.id Q)).mulVec z.val = z.val
  rw [entry_id,Matrix.one_mulVec]

theorem literalClosedToCoker_comp31
    (y : (literal φ f).dg.ZMap T W 0) (x : (literal φ f).dg.ZMap Q T 0) :
    literalClosedToCoker31 φ ((literal φ f).dg.zcomp (zero_add (0:ℤ)) y x) =
      (literalClosedToCoker31 φ y).comp (literalClosedToCoker31 φ x) := by
  apply LinearMap.ext
  intro a
  obtain ⟨z,rfl⟩ := (LinearMap.range Q.down.d₁).mkQ_surjective a
  change (LinearMap.range W.down.d₁).mkQ
      (literalZeroBlock31 φ ((literal φ f).dg.m (zero_add (0:ℤ)) y.val x.val) 0 z) =
    (LinearMap.range W.down.d₁).mkQ
      (literalZeroBlock31 φ y.val 0 (literalZeroBlock31 φ x.val 0 z))
  apply congrArg ((LinearMap.range W.down.d₁).mkQ)
  apply Subtype.ext
  change (raw φ ((literal φ f).dg.m (zero_add (0:ℤ)) y.val x.val)).mulVec z.val =
    (raw φ y.val).mulVec ((raw φ x.val).mulVec z.val)
  rw [entry_mul,Matrix.mulVec_mulVec]

#print axioms literalClosedOne31
#print axioms literalClosedToCoker_one31
#print axioms literalClosedToCoker_comp31
end HigherReconstruction.PointRecovery.Morita.Z2

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T W : Z2.Label F}

theorem onLiteralClosedCoker_one31 (Q : Z2.Label F) :
    onLiteralClosedCoker31 s (Z2.literalClosedOne31 (algebraMap k (P k I)) Q) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  exact congrArg (fun g : Q.down.cok →ₗ[P k I] Q.down.cok => g a)
    (Z2.literalClosedToCoker_one31 (algebraMap k (P k I)) Q)

theorem onLiteralClosedCoker_comp31 (y : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap T W 0) (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0) :
    onLiteralClosedCoker31 s ((Z2.literal (algebraMap k (P k I)) F).dg.zcomp (zero_add (0:ℤ)) y x) =
      (onLiteralClosedCoker31 s y).comp (onLiteralClosedCoker31 s x) := by
  apply LinearMap.ext
  intro a
  exact congrArg (fun g : Q.down.cok →ₗ[P k I] W.down.cok => g a)
    (Z2.literalClosedToCoker_comp31 (algebraMap k (P k I)) y x)

#print axioms onLiteralClosedCoker_one31
#print axioms onLiteralClosedCoker_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
