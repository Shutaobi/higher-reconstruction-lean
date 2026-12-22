import HROriginalKMOpenIntersection

/-! Rebasing a specified actual pair of opens. The new common
object is the pullback of the *same pair scheme*, and the new
projections read both original arrows. No flatness is involved. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace AlgebraicGeometry.Scheme.HROriginalKMRebaseActualPair
open AlgebraicGeometry
universe u
variable {A B W X Y : Scheme.{u}} {f : A ⟶ X} {g : B ⟶ X}
variable {a : W ⟶ A} {b : W ⟶ B}
variable (h : IsPullback a b f g) (p : Y ⟶ X)

abbrev RebasedPair := pullback p (a ≫ f)

def rebasedPairLeft : RebasedPair (a := a) (f := f) p ⟶ pullback p f :=
  pullback.lift (pullback.fst p (a ≫ f)) (pullback.snd p (a ≫ f) ≫ a)
    (by rw [Category.assoc]; exact pullback.condition)

include h in
def rebasedPairRight : RebasedPair (a := a) (f := f) p ⟶ pullback p g :=
  pullback.lift (pullback.fst p (a ≫ f)) (pullback.snd p (a ≫ f) ≫ b)
    (by rw [Category.assoc, ← h.w]; exact pullback.condition)

theorem rebasedPairLeft_toBase :
    rebasedPairLeft (a := a) (f := f) p ≫ pullback.fst p f = pullback.fst p (a ≫ f) :=
  pullback.lift_fst _ _ _

theorem rebasedPairLeft_toOld :
    rebasedPairLeft (a := a) (f := f) p ≫ pullback.snd p f = pullback.snd p (a ≫ f) ≫ a :=
  pullback.lift_snd _ _ _

theorem rebasedPairRight_toBase :
    rebasedPairRight h p ≫ pullback.fst p g = pullback.fst p (a ≫ f) :=
  pullback.lift_fst _ _ _

theorem rebasedPairRight_toOld :
    rebasedPairRight h p ≫ pullback.snd p g = pullback.snd p (a ≫ f) ≫ b :=
  pullback.lift_snd _ _ _

private theorem testOldPair_comm (T : PullbackCone (pullback.fst p f) (pullback.fst p g)) :
    (T.fst ≫ pullback.snd p f) ≫ f = (T.snd ≫ pullback.snd p g) ≫ g := by
  calc
    _ = (T.fst ≫ pullback.fst p f) ≫ p := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    _ = (T.snd ≫ pullback.fst p g) ≫ p := by rw [T.condition]
    _ = _ := by rw [Category.assoc, Category.assoc, pullback.condition]

private def testOldPair (T : PullbackCone (pullback.fst p f) (pullback.fst p g)) : T.pt ⟶ W :=
  h.lift (T.fst ≫ pullback.snd p f) (T.snd ≫ pullback.snd p g) (testOldPair_comm p T)

private theorem testOldPair_left (T : PullbackCone (pullback.fst p f) (pullback.fst p g)) :
    testOldPair h p T ≫ a = T.fst ≫ pullback.snd p f := h.lift_fst _ _ _

private theorem testOldPair_right (T : PullbackCone (pullback.fst p f) (pullback.fst p g)) :
    testOldPair h p T ≫ b = T.snd ≫ pullback.snd p g := h.lift_snd _ _ _

private def newPairTestLift (T : PullbackCone (pullback.fst p f) (pullback.fst p g)) :
    T.pt ⟶ RebasedPair (a := a) (f := f) p :=
  pullback.lift (T.fst ≫ pullback.fst p f) (testOldPair h p T)
    (by rw [← Category.assoc (testOldPair h p T), testOldPair_left, Category.assoc, Category.assoc, pullback.condition])

private theorem newPairTestLift_base (T : PullbackCone (pullback.fst p f) (pullback.fst p g)) :
    newPairTestLift h p T ≫ pullback.fst p (a ≫ f) = T.fst ≫ pullback.fst p f :=
  pullback.lift_fst _ _ _

private theorem newPairTestLift_old (T : PullbackCone (pullback.fst p f) (pullback.fst p g)) :
    newPairTestLift h p T ≫ pullback.snd p (a ≫ f) = testOldPair h p T :=
  pullback.lift_snd _ _ _

theorem rebasedPair_isPullback :
    IsPullback (rebasedPairLeft (a := a) (f := f) p) (rebasedPairRight h p)
      (pullback.fst p f) (pullback.fst p g) := by
  have w : rebasedPairLeft (a := a) (f := f) p ≫ pullback.fst p f =
      rebasedPairRight h p ≫ pullback.fst p g := by rw [rebasedPairLeft_toBase, rebasedPairRight_toBase]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (newPairTestLift h p) ?_ ?_ ?_⟩⟩
  · intro T
    apply pullback.hom_ext
    · rw [Category.assoc, rebasedPairLeft_toBase, newPairTestLift_base]
    · rw [Category.assoc, rebasedPairLeft_toOld, ← Category.assoc, newPairTestLift_old, testOldPair_left]
  · intro T
    apply pullback.hom_ext
    · rw [Category.assoc, rebasedPairRight_toBase, newPairTestLift_base, T.condition]
    · rw [Category.assoc, rebasedPairRight_toOld, ← Category.assoc, newPairTestLift_old, testOldPair_right]
  · intro T m hm₁ hm₂
    apply pullback.hom_ext
    · rw [newPairTestLift_base, ← hm₁, Category.assoc, rebasedPairLeft_toBase]
    · rw [newPairTestLift_old]
      apply h.hom_ext
      · rw [Category.assoc, ← rebasedPairLeft_toOld, ← Category.assoc, hm₁, testOldPair_left]
      · rw [Category.assoc, ← rebasedPairRight_toOld, ← Category.assoc, hm₂, testOldPair_right]

#print axioms rebasedPairLeft_toOld
#print axioms rebasedPairRight_toOld
#print axioms rebasedPair_isPullback

end AlgebraicGeometry.Scheme.HROriginalKMRebaseActualPair
