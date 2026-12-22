import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedChildClosureRead31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalCollisionAncestor31
import Batteries.Tactic.OpenPrivate

/-! Every retained factor of the literal canonical ARRTW closure is
read from an actual ancestor in its own collision tree. That ancestor
is reached by true equality-fibre children; separation of two selected
labels there makes the restricted radius positive. No supplied
laminar family, replacement positions, or chart assumptions. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31ARRTWClusterResidualSquare_pos31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWAllSubsetEllipsoid31

private theorem cf31ARRTWPositiveRadiusOfPair31 {J : Type*} [Fintype J]
    (z : J → ℝ × ℝ) (i j : J) (hij : z i ≠ z j) :
    0 < cf31ARRTWClusterRadius31 Finset.univ z := by
  let m := cf31ARRTWClusterCenter31 Finset.univ z
  have q : ∃ j, z j ≠ m := by
    by_cases h : z i = m
    · exact ⟨j,fun e => hij (h.trans e.symm)⟩
    · exact ⟨i,h⟩
  obtain ⟨j,hj⟩ := q
  apply Real.sqrt_pos.mpr
  let f (i : J) := ((z i - m).1)^2 + ((z i - m).2)^2
  change 0 < ∑ i : J, f i
  exact (cf31ARRTWClusterResidualSquare_pos31 Finset.univ z j hj).trans_le
    (Finset.single_le_sum (s:=Finset.univ) (f:=f)
      (fun i _ => add_nonneg (sq_nonneg (z i-m).1) (sq_nonneg (z i-m).2)) (Finset.mem_univ j))

variable {b n : ℕ}

theorem cf31ARRTWCanonicalAncestor_factorRead31
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (R S : CF31ARRTWRetainedSubset31 b n) (hSR : S.val ⊆ R.val) :
    ∃ B : CF31ARRTWRetainedSubset31 b n, Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) R B ∧
      ∃ hSB : S.val ⊆ B.val,
        0 < cf31ARRTWClusterRadius31 Finset.univ (cf31ARRTWActualChildInParent31 B S hSB w) ∧
        ∀ j : ↥S.val, (w S).val j = cf31ARRTWClusterShape31 Finset.univ
          (cf31ARRTWActualChildInParent31 B S hSB w) j := by
  obtain ⟨B,hRB,hSB,i,j,e⟩ := cf31ARRTWCanonicalCollisionAncestor31 w R S hSR
  have h := cf31ARRTWPositiveRadiusOfPair31 (cf31ARRTWActualChildInParent31 B S hSB w) i j e
  exact ⟨B,hRB,hSB,h,fun j => (cf31ARRTWRetainedChild_onClosure31 B S hSB j w hw h).symm⟩

#print axioms cf31ARRTWCanonicalAncestor_factorRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
