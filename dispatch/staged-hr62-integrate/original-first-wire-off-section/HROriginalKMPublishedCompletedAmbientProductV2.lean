import HROriginalKMPublishedCompletedAmbientGlobal
import HROriginalKMMarkedP1BaseChange
import HROriginalKMRawAmbientFiveProductUP

/-! The actual completed projective ambient represents the product over
the completed base of the five actual pulled-back marked projective
lines. This is the real all-test-scheme statement, with the same old
projective projections and specified scalar projection. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMMarkedP1 HROriginalRawAmbientFiveFactor HROriginalKMPrincipalRingScheme
open HROriginalKMOriginalRawAmbientOverPolynomial HROriginalPublishedCompletedOverPolynomial
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem completedAmbientFactor_square (j : P1Slot) :
    (completedOriginalAmbientToOld K c i hi ≫ rawAmbientToLine K j) ≫ lineToBase (HROriginalWireBase.Raw K) =
      completedOriginalAmbientToBase K c i hi ≫ exactSpecMap (completedAmbientBaseRead K c i hi) := by
  rw [Category.assoc, rawAmbientToLine_over_polynomial,
    (completedOriginalAmbient_isPullback K c i hi).w, completedAmbientBaseRead_toPolynomial]

def completedAmbientFactor (j : P1Slot) :
    completedOriginalAmbient K c i hi ⟶ markedP1Pulled (completedAmbientBaseRead K c i hi) :=
  (markedP1Pullback_isPullback (completedAmbientBaseRead K c i hi)).lift
    (completedOriginalAmbientToOld K c i hi ≫ rawAmbientToLine K j) (completedOriginalAmbientToBase K c i hi)
    (completedAmbientFactor_square K c i hi j)

theorem completedAmbientFactor_reads_old (j : P1Slot) :
    completedAmbientFactor K c i hi j ≫ markedP1PulledToOld (completedAmbientBaseRead K c i hi) =
      completedOriginalAmbientToOld K c i hi ≫ rawAmbientToLine K j :=
  (markedP1Pullback_isPullback (completedAmbientBaseRead K c i hi)).lift_fst _ _ _

theorem completedAmbientFactor_reads_base (j : P1Slot) :
    completedAmbientFactor K c i hi j ≫ markedP1PulledToBase (completedAmbientBaseRead K c i hi) =
      completedOriginalAmbientToBase K c i hi :=
  (markedP1Pullback_isPullback (completedAmbientBaseRead K c i hi)).lift_snd _ _ _

theorem completedOriginalAmbient_is_relativeProduct {W : Scheme.{u}} (p : W ⟶ lineBase (Local.BaseRing c))
    (f : P1Slot → (W ⟶ markedP1Pulled (completedAmbientBaseRead K c i hi)))
    (h : ∀ j, f j ≫ markedP1PulledToBase (completedAmbientBaseRead K c i hi) = p) :
    ∃! l : W ⟶ completedOriginalAmbient K c i hi,
      l ≫ completedOriginalAmbientToBase K c i hi = p ∧ ∀ j, l ≫ completedAmbientFactor K c i hi j = f j := by
  let s := completedAmbientBaseRead K c i hi
  let P := markedP1Pullback_isPullback s
  let Q := completedOriginalAmbient_isPullback K c i hi
  let old : P1Slot → (W ⟶ markedP1 (HROriginalWireBase.Raw K)) := fun j => f j ≫ markedP1PulledToOld s
  have hover : ∀ j, old j ≫ lineToBase (HROriginalWireBase.Raw K) = p ≫ exactSpecMap s := by
    intro j
    change (f j ≫ markedP1PulledToOld s) ≫ lineToBase (HROriginalWireBase.Raw K) = _
    rw [Category.assoc, P.w, ← Category.assoc, h j]
  obtain ⟨m, hm, _⟩ := literalOriginalRawAmbient_is_relativeProduct K (p ≫ exactSpecMap s) old hover
  have hmp : m ≫ originalRawAmbientToPolynomial K = p ≫ publishedCompletionToOriginalPolynomial K c i hi := by
    rw [← completedAmbientBaseRead_toPolynomial]
    exact hm.1
  let g := Q.lift m p hmp
  have gOld : g ≫ completedOriginalAmbientToOld K c i hi = m := Q.lift_fst _ _ _
  have gBase : g ≫ completedOriginalAmbientToBase K c i hi = p := Q.lift_snd _ _ _
  have gF (j) : g ≫ completedAmbientFactor K c i hi j = f j := by
    apply P.hom_ext
    · rw [Category.assoc, completedAmbientFactor_reads_old, ← Category.assoc, gOld, hm.2 j]
    · rw [Category.assoc, completedAmbientFactor_reads_base, gBase, h j]
  refine ⟨g, ⟨gBase, gF⟩, ?_⟩
  intro l hl
  apply Q.hom_ext
  · apply rawAmbientProduct_ext K
    intro j
    have hj : completedAmbientFactor K c i hi j ≫ markedP1PulledToOld s =
        completedOriginalAmbientToOld K c i hi ≫ rawAmbientToLine K j :=
      completedAmbientFactor_reads_old K c i hi j
    calc
      _ = (l ≫ completedAmbientFactor K c i hi j) ≫ markedP1PulledToOld s := by
        simp only [Category.assoc, hj]
      _ = (g ≫ completedAmbientFactor K c i hi j) ≫ markedP1PulledToOld s := by rw [hl.2 j, gF j]
      _ = _ := by simp only [Category.assoc, hj]
  · exact hl.1.trans gBase.symm

#print axioms completedAmbientFactor_reads_old
#print axioms completedAmbientFactor_reads_base
#print axioms completedOriginalAmbient_is_relativeProduct

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
