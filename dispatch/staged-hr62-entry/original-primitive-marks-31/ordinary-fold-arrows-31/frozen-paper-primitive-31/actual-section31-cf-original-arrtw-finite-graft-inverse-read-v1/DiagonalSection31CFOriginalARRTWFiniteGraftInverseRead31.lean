import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildGraftAmbient31

/-! The finite package of actual inverse scales and centers for a
single published chart overlap. Each prescribed edge keeps exactly
its original labelled retained parent and its contained child.
Finite intersection gives one common Cᵏ neighborhood; there is no
abstract target-selection, no altered tree, and no assumed
vector-valued chart inverse equality. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cf31ARRTWActualFiniteGraftInverseReads31 {k : WithTop ℕ∞}
    {J : Type*} [Finite J]
    (parent child : J → CF31ARRTWRetainedSubset31 b n)
    (includeChild : ∀ j, (child j).val ⊆ (parent j).val)
    (P : (B : CF31ARRTWRetainedSubset31 b n) → ↥B.val → E → ℝ × ℝ)
    (N : Set E) (hN : IsOpen N) (y₀ : E) (hyN : y₀ ∈ N)
    (hP : ∀ B i, ContDiffOn ℝ k (P B i) N)
    (A : Set E) (w : E → CF31ARRTWEllipsoidProduct31 b n)
    (hyA : y₀ ∈ A)
    (hw : ∀ y ∈ A, w y ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (read : ∀ y ∈ A, ∀ B i, P B i y = (w y B).val i) :
    ∃ (O : Set E) (a : J → E → CF31MagnifyingStep), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ N ∧
      (∀ j, ContDiffOn ℝ k (a j) O) ∧
      ∀ y ∈ O ∩ A, ∀ j,
        a j y = cf31ARRTWActualChildGraftStep31 (w y) (parent j) (child j) (includeChild j) := by
  classical
  have h (j : J) := cf31ARRTWActualChildGraftStep_ambient31 (parent j) (child j) (includeChild j)
    (P (parent j)) (P (child j)) N hN y₀ hyN (hP (parent j)) (hP (child j)) A w hyA hw
    (fun y hy => read y hy (parent j)) (fun y hy => read y hy (child j))
  let U (j : J) := Classical.choose (h j)
  let a (j : J) := Classical.choose (Classical.choose_spec (h j))
  have spec (j : J) := Classical.choose_spec (Classical.choose_spec (h j))
  let O := N ∩ ⋂ j, U j
  have hO : IsOpen O := hN.inter (isOpen_iInter_of_finite (fun j => (spec j).1))
  have hyO : y₀ ∈ O := ⟨hyN,Set.mem_iInter.mpr (fun j => (spec j).2.1)⟩
  have sub (j : J) : O ⊆ U j := fun y hy => Set.mem_iInter.mp hy.2 j
  refine ⟨O,a,hO,hyO,Set.inter_subset_left,fun j => (spec j).2.2.2.1.mono (sub j),?_⟩
  intro y hy j
  exact (spec j).2.2.2.2 y ⟨sub j hy.1,hy.2⟩

#print axioms cf31ARRTWActualFiniteGraftInverseReads31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
