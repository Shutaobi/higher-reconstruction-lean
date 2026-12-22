import HROriginalKMPublishedCompletedStandardFactorOnChart

/-! Compare actual original completed projective test maps in any
two original frames by the five marked line tests. This is equality
of scheme morphisms on the same completed projective ambient. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMMarkedP1 HROriginalKMMarkedAffineProduct HROriginalKMPrincipalRingScheme
open HROriginalRawAmbientFiveFactor HROriginalRawAmbientFiveFlip HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalRawGraphIntoAmbient
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {A : Type u} [CommRing A]

def originalCompletedAmbientFramePoint (a : OriginalPublishedFrameIndex)
    (p : Local.BaseRing c →+* A) (x : P1Slot → A) :
    Spec (CommRingCat.of A) ⟶ completedOriginalAmbient K c i hi :=
  exactSpecMap (MvPolynomial.eval₂Hom p x) ≫ completedOriginalAmbientIncl K c i hi a

theorem originalCompletedAmbientFramePoint_base (a : OriginalPublishedFrameIndex)
    (p : Local.BaseRing c →+* A) (x : P1Slot → A) :
    originalCompletedAmbientFramePoint K c i hi a p x ≫ completedOriginalAmbientToBase K c i hi =
      exactSpecMap p := by
  rw [originalCompletedAmbientFramePoint, Category.assoc, completedOriginalAmbientIncl_reads_base,
    markedAffineEval_base]

theorem originalCompletedAmbientFramePoint_factor (a : OriginalPublishedFrameIndex)
    (p : Local.BaseRing c →+* A) (x : P1Slot → A) (j : P1Slot) :
    originalCompletedAmbientFramePoint K c i hi a p x ≫ completedAmbientStandardFactor K c i hi j =
      lineTestChart p (x j) ≫ lineInclude (Local.BaseRing c) (frameMarks (asOriginalRawProjectiveFrame a) j) := by
  rw [originalCompletedAmbientFramePoint, Category.assoc, originalCompletedStandardFactor_on_actual_chart,
    ← Category.assoc, markedAffineEval_factor]

theorem originalCompletedAmbientFramePoint_eq (a b : OriginalPublishedFrameIndex)
    (p : Local.BaseRing c →+* A) (x y : P1Slot → A)
    (hSame : ∀ j, frameMarks (asOriginalRawProjectiveFrame a) j =
      frameMarks (asOriginalRawProjectiveFrame b) j → x j = y j)
    (hDiff : ∀ j, frameMarks (asOriginalRawProjectiveFrame a) j ≠
      frameMarks (asOriginalRawProjectiveFrame b) j → x j * y j = 1) :
    originalCompletedAmbientFramePoint K c i hi a p x =
      originalCompletedAmbientFramePoint K c i hi b p y := by
  let f := originalCompletedAmbientFramePoint K c i hi a p x
  let g := originalCompletedAmbientFramePoint K c i hi b p y
  let r : P1Slot → (Spec (CommRingCat.of A) ⟶ markedP1 (Local.BaseRing c)) :=
    fun j => f ≫ completedAmbientStandardFactor K c i hi j
  have hf := originalCompletedAmbientFramePoint_base K c i hi a p x
  have hg := originalCompletedAmbientFramePoint_base K c i hi b p y
  have ur (j : P1Slot) : r j ≫ lineToBase (Local.BaseRing c) = exactSpecMap p := by
    change (f ≫ completedAmbientStandardFactor K c i hi j) ≫ lineToBase (Local.BaseRing c) = _
    rw [Category.assoc, completedAmbientStandardFactor_overBase]
    exact hf
  have he (j : P1Slot) : g ≫ completedAmbientStandardFactor K c i hi j = r j := by
    change originalCompletedAmbientFramePoint K c i hi b p y ≫ completedAmbientStandardFactor K c i hi j =
      originalCompletedAmbientFramePoint K c i hi a p x ≫ completedAmbientStandardFactor K c i hi j
    rw [originalCompletedAmbientFramePoint_factor, originalCompletedAmbientFramePoint_factor]
    exact (lineTestChart_agrees p (x j) (y j)
      (frameMarks (asOriginalRawProjectiveFrame a) j) (frameMarks (asOriginalRawProjectiveFrame b) j)
      (hSame j) (hDiff j)).symm
  obtain ⟨l, _, hu⟩ := completedOriginalAmbient_is_standardRelativeProduct K c i hi (exactSpecMap p) r ur
  exact (hu f ⟨hf, fun _ => rfl⟩).trans (hu g ⟨hg, he⟩).symm

#print axioms originalCompletedAmbientFramePoint_base
#print axioms originalCompletedAmbientFramePoint_factor
#print axioms originalCompletedAmbientFramePoint_eq
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
