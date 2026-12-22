import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralLeafTailConsChild31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildMomentsFinset31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalNestedFamily31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWShapeNeighborhood31

/-! Evaluate the real original canonical tree's reconstruction at
a point of the *same* all-subset closure. Unlike the center-only read,
this works for any mix of zero and positive child radii on a fixed
canonical tree, using the exact native data of that point at every
true edge. The conclusion concerns that literal ordered tail. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWActualOriginalLeafTail_read31
    (w₀ w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (a : Finset (CFDoubleLabels31 b n) → CF31MagnifyingStep)
    (read : ∀ (B : CF31ARRTWRetainedSubset31 b n) (_ : B.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀)
      C (hC : C ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) B.val),
      a C = (cf31ARRTWChildCenterIn31 B C (cf31ARRTWOriginalChildren_proper31 _ _ _ hC).2.1 w,
        cf31ARRTWActualChildRadiusAll31 w B C (cf31ARRTWOriginalChildren_proper31 _ _ _ hC).2.1))
    (B : CF31ARRTWRetainedSubset31 b n) (hB : B.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀)
    (j : ↥B.val) :
    cf31GraftPath ((cf31ARRTWOriginalLeafTail31 (cf31ARRTWCanonicalNestedFamily31 w₀) B.val j).map a) 0 =
      (w B).val j := by
  classical
  let F := cf31ARRTWCanonicalNestedFamily31 w₀
  have laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y :=
    fun X hX Y hY => cf31ARRTWCanonicalNestedFamily_laminar31 w₀ X Y hX hY
  let P (B : CF31ARRTWRetainedSubset31 b n) := ∀ (_ : B.val ∈ F) (j : ↥B.val),
    cf31GraftPath ((cf31ARRTWOriginalLeafTail31 F B.val j).map a) 0 = (w B).val j
  suffices h : ∀ B : CF31ARRTWRetainedSubset31 b n, P B from h B hB j
  intro B
  have W : WellFounded (fun T B : CF31ARRTWRetainedSubset31 b n => T.val.card < B.val.card) :=
    (measure (fun T : CF31ARRTWRetainedSubset31 b n => T.val.card)).wf
  refine W.induction B ?_
  intro A ih hA i
  obtain ⟨C,hC,hi⟩ := cf31ARRTWOriginalChildren_cover31 F
    (cf31ARRTWCanonicalNestedFamily_singleton31 w₀) A.val A.property i.val i.property
  have hC' := (cf31ARRTWOriginalChildren_mem31 F A.val C).mp hC
  let hCA := (cf31ARRTWOriginalChildren_proper31 F A.val C hC).2.1
  have split := cf31ARRTWOriginalLeafTail_consChild31 F A.val C i hC hi laminar
  rw [split,List.map_cons,cf31GraftPath,read A hA C hC]
  by_cases h : 1 < C.card
  · let T : CF31ARRTWRetainedSubset31 b n := ⟨C,h⟩
    have ht : T.val.card < A.val.card := Finset.card_lt_card hC'.2.1
    have e := ih T ht hC'.1 ⟨i.val,hi⟩
    have r : cf31ARRTWActualChildRadiusAll31 w A C hCA = cf31ARRTWActualChildScale31 A T hCA w :=
      dif_pos h
    rw [r]
    change cf31ARRTWChildCenterIn31 A C hCA w +
      cf31ARRTWActualChildScale31 A T hCA w •
        cf31GraftPath ((cf31ARRTWOriginalLeafTail31 F T.val ⟨i.val,hi⟩).map a) 0 = (w A).val i
    rw [e]
    exact (cf31ARRTWActualChildGraftStep_read31 w hw A T hCA ⟨i.val,hi⟩).symm
  · have one : C.card = 1 := by
      have hp := Finset.card_pos.mpr ⟨i.val,hi⟩
      omega
    obtain ⟨k,eq⟩ := Finset.card_eq_one.mp one
    have ik : i.val = k := by simpa only [eq,Finset.mem_singleton] using hi
    have r : cf31ARRTWActualChildRadiusAll31 w A C hCA = 0 := dif_neg h
    have center : cf31ARRTWChildCenterIn31 A C hCA w = (w A).val i := by
      have M := cf31ARRTWActualChildMoments_finset31 w hw A C hCA
      have x : (cf31ARRTWActualParentLeaf31 w A i.val).1 = (cf31ARRTWChildCenterIn31 A C hCA w).1 := by
        have H := M.1
        rw [one,Nat.cast_one,one_mul] at H
        simpa only [eq,Finset.sum_singleton,ik] using H
      have y : (cf31ARRTWActualParentLeaf31 w A i.val).2 = (cf31ARRTWChildCenterIn31 A C hCA w).2 := by
        have H := M.2.1
        rw [one,Nat.cast_one,one_mul] at H
        simpa only [eq,Finset.sum_singleton,ik] using H
      exact (Prod.ext x y).symm.trans (cf31ARRTWActualParentLeaf_mem31 w A i.val i.property)
    rw [r,zero_smul,add_zero,center]

#print axioms cf31ARRTWActualOriginalLeafTail_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
