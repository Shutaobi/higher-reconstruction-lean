import HigherReconstruction.DiagonalBRTVLiteralConeExplicitIdLift31
import HigherReconstruction.DiagonalBRTVLiteralSuspendRightCochain31
import HigherReconstruction.DiagonalBRTVLiteralSuspendPart31
import HigherReconstruction.DiagonalBRTVLiteralStandardConeParts31
import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31

/-! The actual native connecting cycle, shifted to degree zero
into the original literal suspension, is the positive lower
projection of the literal standard cone. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
local notation "L₀" => (literal φ f).dg
local notation "C₀" => (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
local notation "Q₁" => (ULift.up (Factor.literalSuspendFactor31 Q) : Label f)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalConeShiftProj31 : (L₀).ZMap (C₀) (Q₁) 0 :=
  literalSuspendRightCycle31 φ (C₀) Q 0 (literalConeConnectingCycle31 φ Q T h hg)

theorem literalConeShiftProj_raw31 (i : Q.size.idx) (j : (C₀).down.size.idx) :
    raw φ (literalConeShiftProj31 φ Q T h hg).val i j =
      raw φ ((L₀).id (C₀)) (Sum.inr i) j := rfl

theorem literalConeShiftProj_zeroBlock31 (x : (C₀).down.size.part A 0) :
    Factor.literalSuspendPart31 Q 0 (-1) (by decide)
      (literalZeroBlock31 φ (literalConeShiftProj31 φ Q T h hg).val 0 x) =
        (Factor.literalConePartsEquiv31 Q T 0 (-1) (by decide) x).2 := by
  classical
  apply Subtype.ext
  funext i
  change (raw φ (literalConeShiftProj31 φ Q T h hg).val).mulVec x.val i = x.val (Sum.inr i)
  calc
    _ = (raw φ ((L₀).id (C₀))).mulVec x.val (Sum.inr i) := by
      unfold Matrix.mulVec dotProduct
      exact Finset.sum_congr rfl (fun j _ =>
        congrArg (fun c => c * x.val j) (literalConeShiftProj_raw31 φ Q T h hg i j))
    _ = _ := by rw [entry_id, Matrix.one_mulVec]

#print axioms literalConeShiftProj31
#print axioms literalConeShiftProj_raw31
#print axioms literalConeShiftProj_zeroBlock31
end HigherReconstruction.PointRecovery.Morita.Z2
end
