import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualCanonicalParentMoments31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeParentNormParameters31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildScaleZeroIff31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalMaximalChildFibre31

/-! The native weighted center sphere with independent inward
radii is valid on an actual neighborhood of each canonical parent
factor: the reserve is exactly 1 at its center and is continuous
on the same labelled product. No division by any active radius,
and no annulus/cardinality replacement of a child. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWActualChildRadiusAll_continuous31 (P : CF31ARRTWRetainedSubset31 b n)
    (C : Finset (CFDoubleLabels31 b n)) (hCP : C ⊆ P.val) :
    Continuous (fun w : CF31ARRTWEllipsoidProduct31 b n => cf31ARRTWActualChildRadiusAll31 w P C hCP) := by
  by_cases h : 1 < C.card
  · have e : (fun w : CF31ARRTWEllipsoidProduct31 b n => cf31ARRTWActualChildRadiusAll31 w P C hCP) =
        cf31ARRTWActualChildScale31 P ⟨C,h⟩ hCP := funext fun _ => dif_pos h
    rw [e]
    exact cf31ARRTWActualChildScale_continuous31 P ⟨C,h⟩ hCP
  · have e : (fun w : CF31ARRTWEllipsoidProduct31 b n => cf31ARRTWActualChildRadiusAll31 w P C hCP) =
        fun _ => 0 := funext fun _ => dif_neg h
    rw [e]
    exact continuous_const

theorem cf31ARRTWActualCanonicalChildRadius_center31
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (P : CF31ARRTWRetainedSubset31 b n) (hP : P.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀)
    (C : Finset (CFDoubleLabels31 b n))
    (hC : C ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) P.val) :
    cf31ARRTWActualChildRadiusAll31 w₀ P C (cf31ARRTWOriginalChildren_proper31 _ _ _ hC).2.1 = 0 := by
  by_cases h : 1 < C.card
  · let S : CF31ARRTWRetainedSubset31 b n := ⟨C,h⟩
    let hSP := (cf31ARRTWOriginalChildren_proper31 _ _ _ hC).2.1
    have hn : C.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one h)
    obtain ⟨j,hj⟩ := cf31ARRTWCanonicalMaximalChild_eqFibre31 w₀ P hP C hC hn
    obtain ⟨i,hi⟩ := hn
    let I : ↥S.val := ⟨i,hi⟩
    let J : ↥P.val := ⟨i,hSP hi⟩
    have eq : (w₀ P).val J = (w₀ P).val j :=
      (cf31ARRTWCollisionChild_mem31 w₀ P j J).mp (hj ▸ hi)
    have e : C = cf31ARRTWCollisionChild31 w₀ P J :=
      hj.trans (cf31ARRTWCollisionChild_congr31 w₀ P J j eq).symm
    exact (show cf31ARRTWActualChildRadiusAll31 w₀ P C hSP =
        cf31ARRTWActualChildScale31 P S hSP w₀ from dif_pos h).trans
      ((cf31ARRTWActualChildScale_zero_iff31 P S hSP w₀ hw₀ I).mpr e.subset)
  · exact dif_neg h

theorem cf31ARRTWActualCanonicalParentReserve_centerPos31
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (P : CF31ARRTWRetainedSubset31 b n) (hP : P.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀) :
    let C := cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) P.val
    let r (w : CF31ARRTWEllipsoidProduct31 b n) (S : ↥C) :=
      cf31ARRTWActualChildRadiusAll31 w P S.val (cf31ARRTWOriginalChildren_proper31 _ _ _ S.property).2.1
    Continuous (fun w => cf31ARRTWParentRadiusReserve31 (r w)) ∧
      cf31ARRTWParentRadiusReserve31 (r w₀) = 1 ∧
      IsOpen {w | 0 < cf31ARRTWParentRadiusReserve31 (r w)} := by
  classical
  intro C r
  have hR (S : ↥C) : Continuous (fun w => r w S) := cf31ARRTWActualChildRadiusAll_continuous31 _ _ _
  have cont : Continuous (fun w => cf31ARRTWParentRadiusReserve31 (r w)) :=
    continuous_const.sub (continuous_finset_sum Finset.univ (fun S _ => (hR S).pow 2))
  have hr (S : ↥C) : r w₀ S = 0 :=
    cf31ARRTWActualCanonicalChildRadius_center31 w₀ hw₀ P hP S.val S.property
  exact ⟨cont,by simp only [cf31ARRTWParentRadiusReserve31,hr,zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero,sub_zero],isOpen_Ioi.preimage cont⟩

#print axioms cf31ARRTWActualChildRadiusAll_continuous31
#print axioms cf31ARRTWActualCanonicalChildRadius_center31
#print axioms cf31ARRTWActualCanonicalParentReserve_centerPos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
