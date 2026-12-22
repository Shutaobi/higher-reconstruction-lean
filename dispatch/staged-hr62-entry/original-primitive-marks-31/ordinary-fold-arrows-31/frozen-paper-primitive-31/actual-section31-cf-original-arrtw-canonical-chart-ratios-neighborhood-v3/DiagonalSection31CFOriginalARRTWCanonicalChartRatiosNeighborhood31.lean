import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalMaximalChildFibre31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeChartRatioCenter31

/-! Every point of the original all-retained-factor closure has a
genuine open neighborhood satisfying every explicit strict ARRTW
Eq. (6) test for its own canonical finite collision tree. The
proof derives actual center membership and exact denominator
separation from that tree, rather than taking chart eligibility
as another premise. This is openness and coverage of the ratio
domains, not yet a smooth chart inverse or face/Stokes theorem. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWCanonicalMaximalChild_nonempty31
    (w : CF31ARRTWEllipsoidProduct31 b n) (P : CF31ARRTWRetainedSubset31 b n)
    (C : Finset (CFDoubleLabels31 b n))
    (hC : C ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w) P.val) :
    C.Nonempty := by
  have h := (cf31ARRTWOriginalChildren_mem31 (cf31ARRTWCanonicalNestedFamily31 w) P.val C).mp hC
  classical
  unfold cf31ARRTWCanonicalNestedFamily31 at h
  rcases (Finset.mem_filter.mp h.1).2 with ⟨i,rfl⟩ | ⟨T,rfl,_⟩
  · exact ⟨i,Finset.mem_singleton_self _⟩
  · exact Finset.card_pos.mp (lt_trans Nat.zero_lt_one T.property)

theorem cf31ARRTWOriginalCanonicalChartRatios_neighborhood31
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (c : ℝ) (hc : 0 < c) :
    ∃ O : Set (CF31ARRTWEllipsoidProduct31 b n), IsOpen O ∧ w₀ ∈ O ∧
      ∀ w ∈ O, ∀ (P B : CF31ARRTWRetainedSubset31 b n)
        (_hP : P.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀)
        (hB : B.val ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) P.val)
        (C D : Finset (CFDoubleLabels31 b n))
        (hC : C ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) B.val)
        (hD : D ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) P.val)
        (_hne : B.val ≠ D),
        cf31ARRTWChartRatio6SiblingGap31 P B
          (cf31ARRTWOriginalChildren_proper31 _ _ _ hB).2.1 D
          (cf31ARRTWOriginalChildren_proper31 _ _ _ hD).2.1 w ≠ 0 ∧
        cf31ARRTWChartRatio6Native31 P B
          (cf31ARRTWOriginalChildren_proper31 _ _ _ hB).2.1 C D
          (cf31ARRTWOriginalChildren_proper31 _ _ _ hC).2.1
          (cf31ARRTWOriginalChildren_proper31 _ _ _ hD).2.1 w < c := by
  classical
  let R := CF31ARRTWRetainedSubset31 b n
  let L := Finset (CFDoubleLabels31 b n)
  let F := cf31ARRTWCanonicalNestedFamily31 w₀
  let I := {j : R × R × L × L //
    j.1.val ∈ F ∧ j.2.1.val ∈ cf31ARRTWOriginalChildren31 F j.1.val ∧
    j.2.2.1 ∈ cf31ARRTWOriginalChildren31 F j.2.1.val ∧
    j.2.2.2 ∈ cf31ARRTWOriginalChildren31 F j.1.val ∧ j.2.1.val ≠ j.2.2.2}
  let T (j : I) : Set (CF31ARRTWEllipsoidProduct31 b n) :=
    let P := j.val.1
    let B := j.val.2.1
    let C := j.val.2.2.1
    let D := j.val.2.2.2
    let hBP := (cf31ARRTWOriginalChildren_proper31 F P.val B.val j.property.2.1).2.1
    let hCB := (cf31ARRTWOriginalChildren_proper31 F B.val C j.property.2.2.1).2.1
    let hDP := (cf31ARRTWOriginalChildren_proper31 F P.val D j.property.2.2.2.1).2.1
    {w | cf31ARRTWChartRatio6SiblingGap31 P B hBP D hDP w ≠ 0 ∧
      cf31ARRTWChartRatio6Native31 P B hBP C D hCB hDP w < c}
  have hT (j : I) : IsOpen (T j) :=
    cf31ARRTWChartRatio6Native_openCondition31 j.val.1 j.val.2.1
      (cf31ARRTWOriginalChildren_proper31 _ _ _ j.property.2.1).2.1 j.val.2.2.1 j.val.2.2.2
      (cf31ARRTWOriginalChildren_proper31 _ _ _ j.property.2.2.1).2.1
      (cf31ARRTWOriginalChildren_proper31 _ _ _ j.property.2.2.2.1).2.1 c
  have hcT (j : I) : w₀ ∈ T j := by
    obtain ⟨⟨P,B,C,D⟩,hP,hB,hC,hD,hBD⟩ := j
    let hBP := (cf31ARRTWOriginalChildren_proper31 F P.val B.val hB).2.1
    let hCB := (cf31ARRTWOriginalChildren_proper31 F B.val C hC).2.1
    let hDP := (cf31ARRTWOriginalChildren_proper31 F P.val D hD).2.1
    obtain ⟨i,hi⟩ := cf31ARRTWCanonicalMaximalChild_eqFibre31 w₀ P hP B.val hB
      (Finset.card_pos.mp (lt_trans Nat.zero_lt_one B.property))
    obtain ⟨j,hj⟩ := cf31ARRTWCanonicalMaximalChild_eqFibre31 w₀ P hP D hD
      (cf31ARRTWCanonicalMaximalChild_nonempty31 w₀ P D hD)
    have hn : (w₀ P).val i ≠ (w₀ P).val j := by
      intro e
      exact hBD (hi.trans ((cf31ARRTWCollisionChild_congr31 w₀ P i j e).trans hj.symm))
    exact cf31ARRTWChartRatio6_actualCenterMem31 P B C D hBP hCB hDP w₀ hw₀ i j hi hj hn c hc
  refine ⟨⋂ j : I, T j,isOpen_iInter_of_finite hT,Set.mem_iInter.mpr hcT,?_⟩
  intro w hw P B hP hB C D hC hD hne
  exact Set.mem_iInter.mp hw ⟨⟨P,B,C,D⟩,hP,hB,hC,hD,hne⟩

#print axioms cf31ARRTWCanonicalMaximalChild_nonempty31
#print axioms cf31ARRTWOriginalCanonicalChartRatios_neighborhood31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
