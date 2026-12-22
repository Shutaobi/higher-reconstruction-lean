import HigherReconstruction.DiagonalBRTVLiteralSuspendDZero21
import HigherReconstruction.DiagonalBRTVLiteralSuspendDOne31
import HigherReconstruction.DiagonalBRTVLiteralBlockCokerConjugacy31
import HigherReconstruction.DiagonalBRTVMatrixReal

/-! For the actual factor Σ(Σ Q), keep the original suspended
parity coordinates through both passes. Its d₁ is conjugate to
d₁(Q) with no sign on the quotient representative. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor

universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)
local notation "S₁" => (literalSuspendFactor31 Q)
local notation "S₂" => (literalSuspendFactor31 (literalSuspendFactor31 Q))
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private def literalDoubleSuspendOddPart21 : (S₂).size.part A (-1) ≃ₗ[A] Q.size.part A (-1) :=
  (literalSuspendPart31 (S₁) (-1) 0 (by decide)).trans
    (literalSuspendPart31 Q 0 (-1) (by decide))

private def literalDoubleSuspendEvenPart21 : (S₂).size.part A 0 ≃ₗ[A] Q.size.part A 0 :=
  (literalSuspendPart31 (S₁) 0 (-1) (by decide)).trans
    (literalSuspendPart31 Q (-1) 0 (by decide))

theorem literalDoubleSuspendDOne21 (x : (S₂).size.part A (-1)) :
    literalDoubleSuspendEvenPart21 Q ((S₂).d₁ x) =
      Q.d₁ (literalDoubleSuspendOddPart21 Q x) := by
  let y := literalSuspendPart31 (S₁) (-1) 0 (by decide) x
  let e := literalSuspendPart31 Q (-1) 0 (by decide)
  calc
    _ = e (-((S₁).d₀ y)) :=
      congrArg (fun z : (S₁).size.part A (-1) => e z) (literalSuspendDOne31 (S₁) x)
    _ = -(e ((S₁).d₀ y)) := map_neg e _
    _ = -(-(Q.d₁ (literalSuspendPart31 Q 0 (-1) (by decide) y))) :=
      congrArg (fun z : Q.size.part A 0 => -z) (literalSuspendDZero21 Q y)
    _ = _ := neg_neg _

def literalDoubleSuspendCokerOverP21 : (S₂).cok ≃ₗ[A] Q.cok :=
  BlockCoker31.cokerConjugateEquiv31 (S₂).d₁ Q.d₁ (literalDoubleSuspendOddPart21 Q)
    (literalDoubleSuspendEvenPart21 Q) (literalDoubleSuspendDOne21 Q)

theorem literalDoubleSuspendCokerOverP_mk21 (x : (S₂).size.part A 0) :
    literalDoubleSuspendCokerOverP21 Q ((LinearMap.range (S₂).d₁).mkQ x) =
      (LinearMap.range Q.d₁).mkQ (literalSuspendPart31 Q (-1) 0 (by decide)
        (literalSuspendPart31 (S₁) 0 (-1) (by decide) x)) := rfl

#print axioms literalDoubleSuspendDOne21
#print axioms literalDoubleSuspendCokerOverP21
#print axioms literalDoubleSuspendCokerOverP_mk21
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
