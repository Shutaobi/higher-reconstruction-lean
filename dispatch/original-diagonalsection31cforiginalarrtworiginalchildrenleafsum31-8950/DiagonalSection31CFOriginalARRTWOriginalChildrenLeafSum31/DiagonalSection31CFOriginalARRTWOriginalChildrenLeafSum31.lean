import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralChildFamily31
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Actual finite maximal children of one original retained cluster
partition its original leaf set. This is the precise reindexing for
mean and square-moment computations; it does not replace leaf weights
by an unweighted set of centers. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalChildren_biUnion31
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (singletons : ∀ i : CFDoubleLabels31 b n, {i} ∈ F)
    (B : CF31ARRTWRetainedSubset31 b n) :
    (cf31ARRTWOriginalChildren31 F B.val).biUnion id = B.val := by
  classical
  ext i
  constructor
  · intro h
    obtain ⟨C,hC,hi⟩ := Finset.mem_biUnion.mp h
    exact (cf31ARRTWOriginalChildren_proper31 F B.val C hC).2.1 hi
  · intro hi
    obtain ⟨C,hC,hci⟩ := cf31ARRTWOriginalChildren_cover31 F singletons B.val B.property i hi
    exact Finset.mem_biUnion.mpr ⟨C,hC,hci⟩

theorem cf31ARRTWOriginalChildren_leafSum31 {M : Type*} [AddCommMonoid M]
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (singletons : ∀ i : CFDoubleLabels31 b n, {i} ∈ F)
    (laminar : ∀ B ∈ F, ∀ C ∈ F, B ⊆ C ∨ C ⊆ B ∨ Disjoint B C)
    (B : CF31ARRTWRetainedSubset31 b n) (f : CFDoubleLabels31 b n → M) :
    (∑ i ∈ B.val, f i) = ∑ C ∈ cf31ARRTWOriginalChildren31 F B.val, ∑ i ∈ C, f i := by
  classical
  let children := cf31ARRTWOriginalChildren31 F B.val
  have h : Set.PairwiseDisjoint (↑children : Set (Finset (CFDoubleLabels31 b n))) id := by
    intro C hC D hD hne
    exact cf31ARRTWOriginalChildren_disjoint31 F B.val laminar C D hC hD hne
  have e := (Finset.sum_biUnion (f:=f) h)
  rw [show children.biUnion id = B.val from cf31ARRTWOriginalChildren_biUnion31 F singletons B] at e
  exact e

#print axioms cf31ARRTWOriginalChildren_biUnion31
#print axioms cf31ARRTWOriginalChildren_leafSum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
