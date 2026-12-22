import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoBoundaryCases31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairChart31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoAerialGapRange31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleCollarDomain31
import Mathlib.Tactic.NormNum

/-! Actual set-level cover of the boundary of the same original
one-aerial/two-ground compact chart: one shared ground-pair collar,
three native aerial-only charts, and two invariant-triple collars.
No proof of smooth overlaps, orientation compatibility, or Stokes
is inferred from this cover. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoOriginalSixNeighborhoodUnion31 :
    Set (cf31ARRTWOpenEllipsoidClosure31 0 2) :=
  cf31COneTwoGroundPairChartSource31 ∪
    ((⋃ i : Fin 3, cf31COneTwoAerialGapSource31 i) ∪
      (⋃ j : Fin 2, cf31COneTwoTripleChartSource31 j))

theorem cf31COneTwoOriginalSixNeighborhoodUnion_isOpen31 :
    IsOpen cf31COneTwoOriginalSixNeighborhoodUnion31 :=
  cf31COneTwoGroundPairChartSource_isOpen31.union
    ((isOpen_iUnion cf31COneTwoAerialGapSource_isOpen31).union
      (isOpen_iUnion cf31COneTwoTripleChartSource_isOpen31))

theorem cf31COneTwoOriginalTripleFacet_inSameChart31
    (w : cf31ARRTWOpenEllipsoidClosure31 0 2) (j : Fin 2)
    (hH : cf31COneTwoParentH31 w.val=0)
    (hδ : cf31COneTwoParentGroundOffset31 j w.val=0) :
    w ∈ cf31COneTwoTripleChartSource31 j := by
  let X := cf31COneTwoParentX31 w.val
  let D := cf31COneTwoParentD31 w.val
  let H := cf31COneTwoParentH31 w.val
  have hd : D = cf31COneTwoTripleFaceGroundGap31 := (cf31COneTwoParentTriple_values31 w j hH hδ).1
  have hD : 0 < D := by rw [hd]; exact cf31COneTwoTripleFaceGroundGap_pos31
  have hzero : cf31COneTwoParentDelta31 j X D = 0 := hδ
  change 0 < cf31COneTwoRadialRadicand31 (cf31COneTwoParentDelta31 j X D) H ∧
    |cf31COneTwoParentDelta31 j X D| < D
  rw [hzero,show H=0 from hH,abs_zero]
  exact ⟨by norm_num [cf31COneTwoRadialRadicand31],hD⟩

theorem cf31COneTwoOriginalZeroHeightOrGap_cover31 (w : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (h : cf31COneTwoParentH31 w.val=0 ∨ cf31COneTwoParentD31 w.val=0) :
    w ∈ cf31COneTwoOriginalSixNeighborhoodUnion31 := by
  let H := cf31COneTwoParentH31 w.val
  let D := cf31COneTwoParentD31 w.val
  let a := cf31COneTwoParentAerialSite31 w.val
  have hb := cf31COneTwoOriginalBoundaryCases31 w h
  change (0<H ∧ D=0) ∨ (H=0 ∧ D=0 ∧
      (cf31COneTwoParentX31 w.val = -1 ∨ cf31COneTwoParentX31 w.val = 1)) ∨
    (H=0 ∧ 0<D ∧ (a<0 ∨ (0<a ∧ a<1) ∨ 1<a)) ∨
    (∃ j : Fin 2, H=0 ∧ 0<D ∧ cf31COneTwoParentGroundOffset31 j w.val=0) at hb
  have hx : (cf31COneTwoAerialGapRead31 w).1 = a := rfl
  have hGround (e : D=0) : w ∈ cf31COneTwoGroundPairChartSource31 := by
    change D<1/3
    rw [e]
    norm_num
  rcases hb with ⟨_,e⟩ | ⟨_,e,_⟩ | ⟨_,hD,hgap⟩ | ⟨j,hH,_,hj⟩
  · exact Or.inl (hGround e)
  · exact Or.inl (hGround e)
  · apply Or.inr
    apply Or.inl
    apply Set.mem_iUnion.mpr
    rcases hgap with h₀ | h₁ | h₂
    · refine ⟨0,⟨hD,?_⟩⟩
      change (cf31COneTwoAerialGapRead31 w).1 < 0
      rw [hx]
      exact h₀
    · refine ⟨1,⟨hD,?_⟩⟩
      change 0 < (cf31COneTwoAerialGapRead31 w).1 ∧ (cf31COneTwoAerialGapRead31 w).1 < 1
      rw [hx]
      exact h₁
    · refine ⟨2,⟨hD,?_⟩⟩
      change 1 < (cf31COneTwoAerialGapRead31 w).1
      rw [hx]
      exact h₂
  · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j,cf31COneTwoOriginalTripleFacet_inSameChart31 w j hH hj⟩))

#print axioms cf31COneTwoOriginalSixNeighborhoodUnion_isOpen31
#print axioms cf31COneTwoOriginalTripleFacet_inSameChart31
#print axioms cf31COneTwoOriginalZeroHeightOrGap_cover31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
