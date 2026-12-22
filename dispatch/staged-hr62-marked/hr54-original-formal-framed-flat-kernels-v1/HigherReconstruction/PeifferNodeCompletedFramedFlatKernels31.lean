import HigherReconstruction.PeifferNodeCompletedBlowupFrame31
import HigherReconstruction.PeifferNodeCechFormal

/-! Reframe the original exact section rows before base change.
The change of right chart frame is the already checked literal T^j,
and the scalar map and both evaluation maps are unchanged. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

private theorem nodeFrame_exact31 {D L U V W : Type*} [CommRing D]
    [AddCommGroup L] [Module D L] [AddCommGroup U] [Module D U]
    [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W]
    (i : L →ₗ[D] V) (d : V →ₗ[D] W) (e : U ≃ₗ[D] V) (h : Function.Exact i d) :
    Function.Exact (e.symm.toLinearMap.comp i) (d.comp e.toLinearMap) := by
  intro z
  change d (e z) = 0 ↔ ∃ l : L, e.symm (i l) = z
  constructor
  · intro hz
    obtain ⟨l, hl⟩ := (h (e z)).mp hz
    exact ⟨l, (congrArg (fun y : V => e.symm y) hl).trans (e.symm_apply_apply z)⟩
  · rintro ⟨l, hl⟩
    exact (h (e z)).mpr
      ⟨l, (e.apply_symm_apply (i l)).symm.trans (congrArg (fun y : U => e y) hl)⟩

variable (k : Type u) [Field k]

/-- The original scalar section expressed in untwisted U/W charts. -/
def literalNodeFramedGlue0_31 : (cone k : Type u) →ₗ[cone k] Pair k 0 :=
  (literalNodeChartFrames31 k 0).symm.toLinearMap.comp (glue0 k)

/-- The same original line section, now in the right generator W. -/
def literalNodeFramedGlue1_31 : (line k : Type u) →ₗ[cone k] Pair k 0 :=
  (literalNodeChartFrames31 k 1).symm.toLinearMap.comp (glue1 k)

theorem literalNodeFramedGlue0Exact31 :
    Function.Exact (literalNodeFramedGlue0_31 k) (literalNodeFramedDelta31 k 0) :=
  nodeFrame_exact31 (glue0 k) (delta k 0) (literalNodeChartFrames31 k 0) (exact0 k)

theorem literalNodeFramedGlue1Exact31 :
    Function.Exact (literalNodeFramedGlue1_31 k) (literalNodeFramedDelta31 k 1) :=
  nodeFrame_exact31 (glue1 k) (delta k 1) (literalNodeChartFrames31 k 1) (exact1 k)

/-- The actual fixed module is the kernel in the untwisted
chart coordinates, with the original baseEval on every generating tensor. -/
theorem literalCompletedNodeFramedSections0Flat31 [NeZero (2 : k)] :
    Change.Identifies
      (baseEval (reflection k) (formalS k)).toRingHom
      (baseEval (reflection k) (formalS k)).toRingHom.toSemilinearMap
      (literalNodeFramedGlue0_31 k) (literalNodeFramedDelta31 k 0) := by
  have ip : Function.Injective (literalNodeFramedGlue0_31 k) :=
    (literalNodeChartFrames31 k 0).symm.injective.comp (glue0_inj k)
  exact Change.identifies _ _ _ _ (pushforward (k := k)).1 ip
    (literalNodeFramedGlue0Exact31 k) (flat (k := k))

/-- The actual anti-fixed module is the kernel in the same
untwisted coordinates at j=1, with its original lineEval. -/
theorem literalCompletedNodeFramedSections1Flat31 [NeZero (2 : k)] :
    Change.Identifies
      (baseEval (reflection k) (formalS k)).toRingHom
      (lineEval (reflection k) (formalS k))
      (literalNodeFramedGlue1_31 k) (literalNodeFramedDelta31 k 1) := by
  have ip : Function.Injective (literalNodeFramedGlue1_31 k) :=
    (literalNodeChartFrames31 k 1).symm.injective.comp (glue1_inj k)
  exact Change.identifies _ _ _ _ (pushforward (k := k)).2.1 ip
    (literalNodeFramedGlue1Exact31 k) (flat (k := k))

#print axioms literalNodeFramedGlue0Exact31
#print axioms literalNodeFramedGlue1Exact31
#print axioms literalCompletedNodeFramedSections0Flat31
#print axioms literalCompletedNodeFramedSections1Flat31
end HigherReconstruction.ResidueDual.Node.Cech
end
