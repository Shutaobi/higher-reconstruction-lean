import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralChildFamily31
import HigherReconstruction.DiagonalSection31CFOriginalMagnificationGraftPath31

/-! The actual child of an original leaf in ARRTW's nested chart is
unique. Its normalized position at the boundary center is the first
affine step after the containing parent: the child's radius is zero.
A singleton child contributes its own position and no lower path.
Using the literal child family, the normalized tails for every
retained subset have two distinct boundary center values. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalChild_unique31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (B : Finset (CFDoubleLabels31 b n))
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y)
    (i : CFDoubleLabels31 b n) (C D : Finset (CFDoubleLabels31 b n))
    (hC : C ∈ cf31ARRTWOriginalChildren31 F B)
    (hD : D ∈ cf31ARRTWOriginalChildren31 F B) (hiC : i ∈ C) (hiD : i ∈ D) :
    C = D := by
  by_contra h
  have hd := cf31ARRTWOriginalChildren_disjoint31 F B laminar C D hC hD h
  exact (Finset.disjoint_left.mp hd) hiC hiD

theorem cf31ARRTWOriginalRetainedTails_separate31
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (singletons : ∀ i : CFDoubleLabels31 b n, {i} ∈ F)
    (S : CF31ARRTWRetainedSubset31 b n)
    (B : Finset (CFDoubleLabels31 b n)) (hSB : S.val ⊆ B)
    (least : ∀ C ∈ F, S.val ⊆ C → B ⊆ C)
    (pos : Finset (CFDoubleLabels31 b n) → ℝ × ℝ)
    (s : Finset (CFDoubleLabels31 b n) → ℝ)
    (T : CFDoubleLabels31 b n → List CF31MagnifyingStep)
    (apart : ∀ (C ∈ cf31ARRTWOriginalChildren31 F B)
      (D ∈ cf31ARRTWOriginalChildren31 F B), C ≠ D → pos C ≠ pos D)
    (read : ∀ C ∈ cf31ARRTWOriginalChildren31 F B, ∀ i ∈ C,
      ∃ L : List CF31MagnifyingStep, T i = (pos C,s C) :: L ∧
        (s C = 0 ∨ L = [])) :
    ∃ i j : ↥S.val, cf31GraftPath (T i.val) 0 ≠ cf31GraftPath (T j.val) 0 := by
  have hB : 1 < B.card := S.property.trans_le (Finset.card_le_card hSB)
  let Ch := cf31ARRTWOriginalChildren31 F B
  have hcenter (C : Finset (CFDoubleLabels31 b n)) (hC : C ∈ Ch)
      (i : CFDoubleLabels31 b n) (hi : i ∈ C) : cf31GraftPath (T i) 0 = pos C := by
    obtain ⟨L,hL,hs⟩ := read C hC i hi
    rcases hs with hs | hs
    · rw [hL,hs]
      exact (show pos C + (0:ℝ) • cf31GraftPath L 0 = pos C by
        rw [zero_smul,add_zero])
    · rw [hL,hs]
      exact (show pos C + s C • (0 : ℝ × ℝ) = pos C by rw [smul_zero,add_zero])
  obtain ⟨i,j,_,_,_,_,_,_,_,hij⟩ :=
    cf31ARRTW_originalLeastAncestor_children31 F S B hSB least Ch
      (cf31ARRTWOriginalChildren_cover31 F singletons B hB)
      (fun C hC => (cf31ARRTWOriginalChildren_proper31 F B C hC).2.2)
      (fun C hC _ => (cf31ARRTWOriginalChildren_proper31 F B C hC).1)
      pos apart (fun i => cf31GraftPath (T i) 0) hcenter
  exact ⟨i,j,hij⟩

#print axioms cf31ARRTWOriginalChild_unique31
#print axioms cf31ARRTWOriginalRetainedTails_separate31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
