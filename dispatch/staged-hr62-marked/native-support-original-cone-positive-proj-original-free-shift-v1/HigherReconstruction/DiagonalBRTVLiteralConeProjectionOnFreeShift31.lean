import HigherReconstruction.DiagonalBRTVLiteralConeCokerPushoutBlock31
import HigherReconstruction.DiagonalBRTVLiteralShiftCokSign31

/-! On the exact original odd free-reduction carrier, the lower
cone Coker projection followed by sign removal is the original
shift-quotient map. This uses the genuine original bottom map and
its checked raw-block representative, without asserting freeness. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q T : Factor A f)
variable {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
local notation "B₀" => BlockCoker31.block31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0)
local notation "J₀" => LinearMap.range (literalShiftScalar31 Q)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalConeCokerSignedProj_onOriginalFreeShift_mk31 (x : Q.size.part A (-1)) :
    literalConeCokerProj31 Q T h hg
      (literalConeCokerBottom31 Q T h hg ((J₀).mkQ x)) =
    (LinearMap.range (-Q.d₀)).mkQ x := by
  let p := BlockCoker31.proj31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0)
  calc
    _ = p ((LinearMap.range (B₀)).mkQ (0,x)) :=
      congrArg p (literalConeCokerRawPushoutRight_mk31 Q T h hg x)
    _ = _ := BlockCoker31.proj_mk31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0) (0,x)

theorem literalConeCokerRemoveSignProj_onOriginalFreeShift31 (x : literalShiftFree31 Q) :
    literalShiftCokRemoveSign31 Q
      (literalConeCokerProj31 Q T h hg (literalConeCokerBottom31 Q T h hg x)) =
    literalShiftProj31 Q x := by
  obtain ⟨z,rfl⟩ := (J₀).mkQ_surjective x
  calc
    _ = literalShiftCokRemoveSign31 Q ((LinearMap.range (-Q.d₀)).mkQ z) :=
      congrArg (literalShiftCokRemoveSign31 Q) (literalConeCokerSignedProj_onOriginalFreeShift_mk31 Q T h hg z)
    _ = (LinearMap.range Q.d₀).mkQ z := literalShiftCokRemoveSign_mk31 Q z
    _ = _ := (literalShiftProj_mk31 Q z).symm

#print axioms literalConeCokerSignedProj_onOriginalFreeShift_mk31
#print axioms literalConeCokerRemoveSignProj_onOriginalFreeShift31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
