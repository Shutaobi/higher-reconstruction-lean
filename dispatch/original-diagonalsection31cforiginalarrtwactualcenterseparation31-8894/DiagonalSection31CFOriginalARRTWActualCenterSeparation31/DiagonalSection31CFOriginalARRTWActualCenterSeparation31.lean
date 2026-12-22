import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralChildFamily31
import Mathlib.Topology.ContinuousOn

/-! The already established distinct child centers of a given native
labelled ARRTW chart stay separated on one genuine common open
neighborhood. This uses the literal maximal children, not a new
arbitrary profile of indices. This is the local stability needed when
allowing a subset of the fixed chart's active radii to become positive. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ} {X : Type*} [TopologicalSpace X]

theorem cf31ARRTWOriginalActualCenterSeparation_nhds31
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (N : Set X) (hN : IsOpen N) (x : X) (hx : x ∈ N)
    (a : Finset (CFDoubleLabels31 b n) → X → ℝ × ℝ)
    (ha : ∀ B ∈ F, ContinuousOn (a B) N)
    (apart : ∀ B ∈ F, ∀ C ∈ cf31ARRTWOriginalChildren31 F B,
      ∀ D ∈ cf31ARRTWOriginalChildren31 F B, C ≠ D → a C x ≠ a D x) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ⊆ N ∧
      ∀ y ∈ O, ∀ B ∈ F, ∀ C ∈ cf31ARRTWOriginalChildren31 F B,
        ∀ D ∈ cf31ARRTWOriginalChildren31 F B, C ≠ D → a C y ≠ a D y := by
  let I := {B // B ∈ F}
  let T (B : I) := {C // C ∈ cf31ARRTWOriginalChildren31 F B.val}
  let J := Σ B : I, T B × T B
  let P (j : J) : Set X := {y | j.2.1.val = j.2.2.val ∨ a j.2.1.val y ≠ a j.2.2.val y}
  let O := N ∩ ⋂ j : J, P j
  have hO : IsOpen O := by
    have S (j : J) : IsOpen (N ∩ P j) := by
      obtain ⟨B,C,D⟩ := j
      by_cases e : C.val = D.val
      · have he : P ⟨B,C,D⟩ = Set.univ := by
          ext y
          exact iff_true_intro (Or.inl e)
        rw [he,Set.inter_univ]
        exact hN
      · have hC : C.val ∈ F := ((cf31ARRTWOriginalChildren_mem31 F B.val C.val).mp C.property).1
        have hD : D.val ∈ F := ((cf31ARRTWOriginalChildren_mem31 F B.val D.val).mp D.property).1
        let f (y : X) := (a C.val y,a D.val y)
        have hf : ContinuousOn f N := (ha C.val hC).prodMk (ha D.val hD)
        let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | z.1 ≠ z.2}
        have hU : IsOpen U := (isClosed_eq continuous_fst continuous_snd).isOpen_compl
        have he : P ⟨B,C,D⟩ = f ⁻¹' U := by
          ext y
          exact ⟨fun h => h.resolve_left e,Or.inr⟩
        rw [he]
        exact hf.isOpen_inter_preimage hN hU
    have hEq : O = N ∩ ⋂ j : J, N ∩ P j := by
      ext y
      constructor
      · rintro ⟨hy,hm⟩
        exact ⟨hy,Set.mem_iInter.mpr (fun j => ⟨hy,Set.mem_iInter.mp hm j⟩)⟩
      · rintro ⟨hy,hm⟩
        exact ⟨hy,Set.mem_iInter.mpr (fun j => (Set.mem_iInter.mp hm j).2)⟩
    rw [hEq]
    exact hN.inter (isOpen_iInter_of_finite S)
  have hP₀ (j : J) : x ∈ P j := by
    obtain ⟨B,C,D⟩ := j
    by_cases e : C.val = D.val
    · exact Or.inl e
    · exact Or.inr (apart B.val B.property C.val C.property D.val D.property e)
  refine ⟨O,hO,⟨hx,Set.mem_iInter.mpr hP₀⟩,Set.inter_subset_left,?_⟩
  intro y hy B hB C hC D hD hne
  let j : J := ⟨⟨B,hB⟩,⟨C,hC⟩,⟨D,hD⟩⟩
  exact (Set.mem_iInter.mp hy.2 j).resolve_left hne

#print axioms cf31ARRTWOriginalActualCenterSeparation_nhds31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
