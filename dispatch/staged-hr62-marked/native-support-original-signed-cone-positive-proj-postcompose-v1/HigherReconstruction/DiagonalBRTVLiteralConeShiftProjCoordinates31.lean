import HigherReconstruction.DiagonalBRTVLiteralConePositiveProjection31
import HigherReconstruction.DiagonalBRTVLiteralSuspendPart31
import HigherReconstruction.DiagonalBRTVLiteralStandardConeParts31
import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31

/-! The checked positive degree-zero projection, read in the
original suspended odd coordinates of the actual standard cone.
The previous auxiliary suspension-cochain repositioning is not used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
private abbrev literalConeProjCoordinatesTable31 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalConeProjCoordinatesTable31 φ f
local notation "C₀" => (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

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
    _ = _ := by rw [entry_id,Matrix.one_mulVec]

#print axioms literalConeShiftProj_zeroBlock31
end HigherReconstruction.PointRecovery.Morita.Z2
end
