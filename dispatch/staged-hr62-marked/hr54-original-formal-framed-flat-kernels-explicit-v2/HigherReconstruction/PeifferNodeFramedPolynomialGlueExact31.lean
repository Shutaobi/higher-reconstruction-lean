import HigherReconstruction.PeifferNodeCompletedBlowupFrame31

/-! Untwisted polynomial section rows in the original right frame.
The actual module arguments are shared once, not inferred from
coercions for Function.Exact. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u

theorem literalNodeFrameExactGeneric31 {D L U V W : Type*} [CommRing D]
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

def literalNodeFramedGlue0Exact31 :=
  @literalNodeFrameExactGeneric31 ↥(cone k) ↥(cone k) (Pair k 0) (Pair k 0) (Laurent k)
    (inferInstanceAs (CommRing ↥(cone k)))
    (inferInstanceAs (AddCommGroup ↥(cone k))) (inferInstanceAs (Module ↥(cone k) ↥(cone k)))
    (inferInstanceAs (AddCommGroup (Pair k 0))) (inferInstanceAs (Module ↥(cone k) (Pair k 0)))
    (inferInstanceAs (AddCommGroup (Pair k 0))) (inferInstanceAs (Module ↥(cone k) (Pair k 0)))
    (inferInstanceAs (AddCommGroup (Laurent k))) (inferInstanceAs (Module ↥(cone k) (Laurent k)))
    (glue0 k) (delta k 0) (literalNodeChartFrames31 k 0) (exact0 k)

def literalNodeFramedGlue1Exact31 :=
  @literalNodeFrameExactGeneric31 ↥(cone k) ↥(line k) (Pair k 0) (Pair k 1) (Laurent k)
    (inferInstanceAs (CommRing ↥(cone k)))
    (inferInstanceAs (AddCommGroup ↥(line k))) (inferInstanceAs (Module ↥(cone k) ↥(line k)))
    (inferInstanceAs (AddCommGroup (Pair k 0))) (inferInstanceAs (Module ↥(cone k) (Pair k 0)))
    (inferInstanceAs (AddCommGroup (Pair k 1))) (inferInstanceAs (Module ↥(cone k) (Pair k 1)))
    (inferInstanceAs (AddCommGroup (Laurent k))) (inferInstanceAs (Module ↥(cone k) (Laurent k)))
    (glue1 k) (delta k 1) (literalNodeChartFrames31 k 1) (exact1 k)

#print axioms literalNodeFramedGlue0Exact31
#print axioms literalNodeFramedGlue1Exact31
end HigherReconstruction.ResidueDual.Node.Cech
end
