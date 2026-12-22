import HigherReconstruction.DiagonalBRTVLiteralSuspendDOne31
import HigherReconstruction.DiagonalBRTVLiteralBlockCokerConjugacy31
import HigherReconstruction.DiagonalBRTVLiteralShiftCoker31

/-! Fix the positive output read to the original odd coker d₀.
The minus sign in the suspended differential is absorbed in its
domain change of coordinates, not in the connecting output. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private def literalNegParityEquiv31 :
    Q.size.part A 0 ≃ₗ[A] Q.size.part A 0 :=
  LinearEquiv.ofLinear (-LinearMap.id) (-LinearMap.id)
    (by
      apply LinearMap.ext
      intro x
      exact neg_neg x)
    (by
      apply LinearMap.ext
      intro x
      exact neg_neg x)

def literalSuspendCoker31 :
    (literalSuspendFactor31 Q).cok ≃ₗ[A] literalShiftCok31 Q :=
  BlockCoker31.cokerConjugateEquiv31 (literalSuspendFactor31 Q).d₁ Q.d₀
    ((literalSuspendPart31 Q (-1) 0 (by decide)).trans (literalNegParityEquiv31 Q))
    (literalSuspendPart31 Q 0 (-1) (by decide)) (by
      intro x
      rw [literalSuspendDOne31 Q]
      change -(Q.d₀ (literalSuspendPart31 Q (-1) 0 (by decide) x)) =
        Q.d₀ (-(literalSuspendPart31 Q (-1) 0 (by decide) x))
      exact (map_neg Q.d₀ _).symm)

theorem literalSuspendCoker_mk31 (x : (literalSuspendFactor31 Q).size.part A 0) :
    literalSuspendCoker31 Q ((LinearMap.range (literalSuspendFactor31 Q).d₁).mkQ x) =
      (LinearMap.range Q.d₀).mkQ (literalSuspendPart31 Q 0 (-1) (by decide) x) := rfl

#print axioms literalSuspendCoker31
#print axioms literalSuspendCoker_mk31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
