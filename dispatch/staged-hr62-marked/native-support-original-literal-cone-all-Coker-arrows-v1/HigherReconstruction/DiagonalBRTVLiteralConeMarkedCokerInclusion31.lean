import HigherReconstruction.DiagonalBRTVLiteralConeTestArrows31
import HigherReconstruction.DiagonalBRTVLiteralConeCokerPushoutMaps31
import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31

/-! The actual literal f and the actual Test inclusion i read
as the same f₀ and first component map of the original pushout.
Both equations are before projection or passage to stable classes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
local notation "C₀" => Factor.literalConeFactor31 Q T g h hg
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalConeInput_closedToCoker31 :
    literalClosedToCoker31 φ (literalConeInput31 φ Q T h hg) =
      Factor.literalConeSourceCokerMap31 Q T h hg := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (LinearMap.range Q.d₁).mkQ_surjective x
  calc
    _ = (LinearMap.range T.d₁).mkQ (Factor.literalEvenMatrixPart31 Q T g h 0 y) :=
      literalClosedToCoker_mk31 φ (literalConeInput31 φ Q T h hg) y
    _ = _ := (Factor.literalConeSourceCokerMap_mk31 Q T h hg y).symm

theorem literalConeIncl_zeroBlock31 (x : T.size.part A 0) :
    literalZeroBlock31 φ (literalConeInclusion31 φ Q T h hg).val 0 x =
      (Factor.literalConePartsEquiv31 Q T 0 (-1) (by decide)).symm (x,0) := by
  classical
  apply Subtype.ext
  funext i
  cases i with
  | inl i =>
      change ((1 : Matrix T.size.idx T.size.idx A).mulVec x.val) i=x.val i
      rw [Matrix.one_mulVec]
  | inr i =>
      change ((0 : Matrix Q.size.idx T.size.idx A).mulVec x.val) i=0
      simp only [Matrix.zero_mulVec,Pi.zero_apply]

theorem literalConeIncl_closedToCoker31 :
    literalClosedToCoker31 φ (literalConeInclusion31 φ Q T h hg) = Factor.literalConeCokerIncl31 Q T h hg := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (LinearMap.range T.d₁).mkQ_surjective x
  rw [literalClosedToCoker_mk31,literalConeIncl_zeroBlock31,Factor.literalConeCokerIncl_mk31]

#print axioms literalConeInput_closedToCoker31
#print axioms literalConeIncl_zeroBlock31
#print axioms literalConeIncl_closedToCoker31
end HigherReconstruction.PointRecovery.Morita.Z2
end
