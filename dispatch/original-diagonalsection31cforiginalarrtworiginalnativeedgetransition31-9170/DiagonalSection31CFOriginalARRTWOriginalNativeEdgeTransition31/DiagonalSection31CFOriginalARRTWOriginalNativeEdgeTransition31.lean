import HigherReconstruction.DiagonalSection31CFOriginalARRTWGraftClosurePacket31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildGraftAmbient31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildMomentsFinset31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalChildCenterIn31
import Batteries.Tactic.OpenPrivate

/-! Smooth transition to the true child centre and radius in a
second native corner chart. On the source chart the relevant
parent/child coordinates are the actual installed normalized
retained tail factors, not abstract point data. The target child
may collapse (positive radius is not assumed), and a terminal
child contributes no radial coordinate. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31ARRTWActualChildCenter_singleton31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildMomentsFinset31

variable {b n : ℕ}

theorem cf31ARRTWOriginalNativeEdgeTransition_read31 {k : WithTop ℕ∞}
    {C : Finset (Slot b n)} {N : Set (Chart ℝ b n)} {x₀ : Chart ℝ b n}
    {Z : CF31ARRTWOriginalTails31 b n}
    (F : CF31ARRTWOriginalShapeNeighborhood31 k N x₀ Z)
    (I : CF31ARRTWOriginalGraftIngress31 C N Z)
    (L : CF31ARRTWOriginalGraftClosure31 F I)
    (x : CF31ARRTWOriginalRelative31 C F.O)
    (P : CF31ARRTWRetainedSubset31 b n)
    (S : Finset (CFDoubleLabels31 b n)) (hS : S.Nonempty) (hSP : S ⊆ P.val) :
    ∃ (U : Set (Chart ℝ b n)) (a : Chart ℝ b n → CF31MagnifyingStep),
      IsOpen U ∧ x.val ∈ U ∧ U ⊆ F.O ∧ ContDiffOn ℝ k a U ∧
      ∀ y : CF31ARRTWOriginalRelative31 C F.O, y.val ∈ U →
        a y.val = (cf31ARRTWChildCenterIn31 P S hSP (L.κ y).val,
          cf31ARRTWActualChildRadiusAll31 (L.κ y).val P S hSP) := by
  classical
  by_cases h : 1 < S.card
  · let T : CF31ARRTWRetainedSubset31 b n := ⟨S,h⟩
    let E : Set (Chart ℝ b n) := F.O ∩ cf31A8CornerSector C
    let w (y : Chart ℝ b n) : CF31ARRTWEllipsoidProduct31 b n :=
      if hy : y ∈ E then (L.κ ⟨y,hy⟩).val else (L.κ x).val
    have rwL (y : CF31ARRTWOriginalRelative31 C F.O) : w y.val = (L.κ y).val := dif_pos y.property
    have hw (y : Chart ℝ b n) (hy : y ∈ E) : w y ∈ cf31ARRTWOpenEllipsoidClosure31 b n := by
      rw [show w y = (L.κ ⟨y,hy⟩).val from dif_pos hy]
      exact (L.κ ⟨y,hy⟩).property
    have read (y : Chart ℝ b n) (hy : y ∈ E) (B : CF31ARRTWRetainedSubset31 b n) (i : ↥B.val) :
        cf31ARRTWOriginalTailShape31 Z B i y = (w y B).val i :=
      ((L.shape_read ⟨y,hy⟩ B i).symm).trans (congrArg (fun v => (v B).val i) (rwL ⟨y,hy⟩).symm)
    obtain ⟨U,a,hU,hx,hsub,hs,hread⟩ :=
      cf31ARRTWActualChildGraftStep_ambient31 P T hSP
        (cf31ARRTWOriginalTailShape31 Z P) (cf31ARRTWOriginalTailShape31 Z T)
        F.O F.isOpen_O x.val x.property.1 (F.shape_smooth P) (F.shape_smooth T)
        E w x.property hw (fun y hy i => read y hy P i) (fun y hy i => read y hy T i)
    refine ⟨U,a,hU,hx,hsub,hs,?_⟩
    intro y hy
    have e := hread y.val ⟨hy,y.property⟩
    rw [rwL y] at e
    refine e.trans ?_
    exact Prod.ext rfl (show cf31ARRTWActualChildRadiusAll31 (L.κ y).val P S hSP =
      cf31ARRTWActualChildScale31 P T hSP (L.κ y).val from dif_pos h).symm
  · have hOne : S.card = 1 := by have p := Finset.card_pos.mpr hS; omega
    obtain ⟨i,e⟩ := Finset.card_eq_one.mp hOne
    subst S
    let j : ↥P.val := ⟨i,hSP (Finset.mem_singleton_self _)⟩
    let a (y : Chart ℝ b n) : CF31MagnifyingStep := (cf31ARRTWOriginalTailShape31 Z P j y,0)
    refine ⟨F.O,a,F.isOpen_O,x.property.1,Set.Subset.rfl,
      (F.shape_smooth P j).prodMk contDiffOn_const,?_⟩
    intro y _
    have ce : cf31ARRTWChildCenterIn31 P {i} hSP (L.κ y).val = ((L.κ y).val P).val j :=
      (cf31ARRTWActualChildCenter_singleton31 _ P i hSP).trans
        (cf31ARRTWActualParentLeaf_mem31 _ P i j.property)
    exact Prod.ext ((L.shape_read y P j).symm.trans ce.symm)
      (show cf31ARRTWActualChildRadiusAll31 (L.κ y).val P {i} hSP = 0 from dif_neg h).symm

#print axioms cf31ARRTWOriginalNativeEdgeTransition_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
