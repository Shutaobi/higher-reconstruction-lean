import HigherReconstruction.DiagonalBRTVLiteralEvenIntertwiner31
import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31

/-! An ambient scalar is multiplication by the actual (P)-entry on
the actual literal matrix identity, not the (k)-module scalar on Hom. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita FormalDiagonalHessian
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {f : A} (φ : k →+* A)

def literalAmbientScalarClosed31 (Q : Z2.Label f) (p : A) :
    (Z2.literal φ f).dg.ZMap Q Q 0 := by
  classical
  let b := Z2.raw φ ((Z2.literal φ f).dg.id Q)
  have hb : b = 1 := Z2.entry_id φ Q
  have he : b ∈ Q.down.size.entries Q.down.size A 0 := ((Z2.literal φ f).dg.id Q).property
  exact literalClosedOfEvenIntertwiner31 φ (p • b)
    ((Q.down.size.entries Q.down.size A 0).smul_mem p he) (by
      rw [hb, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul])

theorem literalAmbientScalarClosed_raw31 (Q : Z2.Label f) (p : A) :
    Z2.raw φ (literalAmbientScalarClosed31 φ Q p).val =
      p • Z2.raw φ ((Z2.literal φ f).dg.id Q) := rfl

theorem literalAmbientScalarClosedCoker31 (Q : Z2.Label f) (p : A) :
    Z2.literalClosedToCoker31 φ (literalAmbientScalarClosed31 φ Q p) =
      p • (LinearMap.id : Q.down.cok →ₗ[A] Q.down.cok) := by
  classical
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (LinearMap.range Q.down.d₁).mkQ_surjective y
  rw [Z2.literalClosedToCoker_mk31]
  change (LinearMap.range Q.down.d₁).mkQ
      (Z2.literalZeroBlock31 φ (literalAmbientScalarClosed31 φ Q p).val 0 x) =
    p • (LinearMap.range Q.down.d₁).mkQ x
  rw [← map_smul]
  apply congrArg ((LinearMap.range Q.down.d₁).mkQ)
  apply Subtype.ext
  change (Z2.raw φ (literalAmbientScalarClosed31 φ Q p).val).mulVec x.val = p • x.val
  rw [literalAmbientScalarClosed_raw31, Z2.entry_id, Matrix.smul_mulVec, Matrix.one_mulVec]

#print axioms literalAmbientScalarClosed31
#print axioms literalAmbientScalarClosed_raw31
#print axioms literalAmbientScalarClosedCoker31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
