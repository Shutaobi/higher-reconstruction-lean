import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralLeafTailChild31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralChildCenter31

/-! Consume the given positions and radii of one centered published
ARRTW chart on its actual doubled nested tree, and derive the full
retained-subset path packet at the original smoothness order. Its
combinatorial sign and original leaf labels do not depend on that order.
The coordinates and original raw reinsertion still belong to the
published chart; this theorem doesn't construct a smooth compact atlas. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalRetainedPaths_packetOrder31 {k : WithTop ℕ∞}
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (root : (Finset.univ : Finset (CFDoubleLabels31 b n)) ∈ F)
    (singletons : ∀ i : CFDoubleLabels31 b n, {i} ∈ F)
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y)
    (N : Set (Chart ℝ b n)) (y₀ : Chart ℝ b n)
    (a : Finset (CFDoubleLabels31 b n) → (Chart ℝ b n → ℝ × ℝ) × (Chart ℝ b n → ℝ))
    (smooth : ∀ C ∈ F, ContDiffOn ℝ k (a C).1 N ∧ ContDiffOn ℝ k (a C).2 N)
    (active : ∀ C ∈ F, 1 < C.card → C ≠ Finset.univ → (a C).2 y₀ = 0)
    (apart : ∀ B ∈ F, ∀ C ∈ cf31ARRTWOriginalChildren31 F B,
      ∀ D ∈ cf31ARRTWOriginalChildren31 F B, C ≠ D → (a C).1 y₀ ≠ (a D).1 y₀)
    (S : CF31ARRTWRetainedSubset31 b n) :
    ∃ (l : List ((Chart ℝ b n → ℝ × ℝ) × (Chart ℝ b n → ℝ)))
      (Z : CFDoubleLabels31 b n → List ((Chart ℝ b n → ℝ × ℝ) × (Chart ℝ b n → ℝ))),
      (∀ i ∈ S.val, (cf31ARRTWOriginalLeafPath31 F i).map a = l ++ Z i) ∧
      (∀ f ∈ l, ∃ C ∈ F, f = a C) ∧
      (∀ i ∈ S.val, ∀ f ∈ Z i, ContDiffOn ℝ k f.1 N ∧ ContDiffOn ℝ k f.2 N) ∧
      ∃ i j : ↥S.val,
        cf31GraftPath ((Z i.val).map (fun f => (f.1 y₀,f.2 y₀))) 0 ≠
          cf31GraftPath ((Z j.val).map (fun f => (f.1 y₀,f.2 y₀))) 0 := by
  classical
  obtain ⟨B,hBF,hSB,least⟩ := cf31ARRTW_originalRetainedLeastAncestor31 F root laminar S
  obtain ⟨i₀,hi₀⟩ : S.val.Nonempty :=
    Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
  let l := (cf31ARRTWOriginalCommonPrefix31 F B ⟨i₀,hSB hi₀⟩).map a
  let Z (i : CFDoubleLabels31 b n) := if h : i ∈ B
    then (cf31ARRTWOriginalLeafTail31 F B ⟨i,h⟩).map a else []
  have hz (i : CFDoubleLabels31 b n) (hi : i ∈ B) :
      Z i = (cf31ARRTWOriginalLeafTail31 F B ⟨i,hi⟩).map a := dif_pos hi
  refine ⟨l,Z,?_,?_,?_,?_⟩
  · intro i hi
    rw [hz i (hSB hi)]
    exact (congrArg (fun m => m.map a)
      (cf31ARRTWOriginalLeafPath_split31 F B hBF ⟨i₀,hSB hi₀⟩ ⟨i,hSB hi⟩ laminar)).trans
      (List.map_append ..)
  · intro f hf
    obtain ⟨C,hC,hfC⟩ := List.mem_map.mp hf
    exact ⟨C,((cf31ARRTWOriginalCommonPrefix_mem31 F B ⟨i₀,hSB hi₀⟩ C).mp hC).1,hfC.symm⟩
  · intro i hi f hf
    rw [hz i (hSB hi)] at hf
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hf
    exact smooth C ((cf31ARRTWOriginalLeafTail_mem31 F B ⟨i,hSB hi⟩ C).mp hC).1.1
  · let T (i : CFDoubleLabels31 b n) := (Z i).map (fun f => (f.1 y₀,f.2 y₀))
    apply cf31ARRTWOriginalRetainedTails_separate31 F singletons S B hSB least
        (fun C => (a C).1 y₀) (fun C => (a C).2 y₀) T (apart B hBF)
    intro C hC i hi
    obtain ⟨hCF,hCB,hnot⟩ := cf31ARRTWOriginalChildren_proper31 F B C hC
    have hiB : i ∈ B := hCB hi
    obtain ⟨m,hm,hsize⟩ :=
      cf31ARRTWOriginalLeafTail_startsAtChild31 F B C ⟨i,hiB⟩ hC hi laminar
    have hroot : C ≠ Finset.univ := by
      intro e
      apply hnot
      rw [e]
      exact Finset.subset_univ B
    refine ⟨(m.map a).map (fun f => (f.1 y₀,f.2 y₀)),?_,?_⟩
    · simp only [T,hz i hiB,hm,List.map_cons]
    · rcases hsize with hmany | hend
      · exact Or.inl (active C hCF hmany hroot)
      · exact Or.inr (by rw [hend]; rfl)

#print axioms cf31ARRTWOriginalRetainedPaths_packetOrder31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
