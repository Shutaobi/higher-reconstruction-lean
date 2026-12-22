import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairParentRange31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoParentScalarSlots31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoInvariantTriples31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildScaleRead31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedChildClosureRead31
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! On the original D<1/2 region both invariant triples are read
from the *same* already-installed whole factor, even when D=H=0.
Their normalization uses actual nonzero restricted radius. In
particular a lift of the ground collar's scalar parent cannot choose
different triple coordinates. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoGroundPairTriplePoints31 (j : Fin 2) (p : CF31COneTwoGroundPairParentScalar31)
    (i : ↥(cf31COneTwoTriple31 j).val) : ℝ × ℝ :=
  match i.val with
  | .inl _ => (p.1/2,p.2.1)
  | .inr (.inl _) => (p.1/2,-p.2.1)
  | .inr (.inr k) => (cf31COneTwoParentRawGround31 p.1 p.2.2 k,0)

private theorem cf31COneTwoGroundPairTriple_parentRawRead31 (j : Fin 2)
    (w : cf31ARRTWOpenEllipsoidClosure31 0 2) (i : ↥(cf31COneTwoTriple31 j).val) :
    cf31ARRTWActualChildInParent31 (cf31ARRTWWholeRetained31 0 2) (cf31COneTwoTriple31 j)
      (Finset.subset_univ _) w.val i =
      cf31COneTwoGroundPairTriplePoints31 j (cf31COneTwoGroundPairParentRead31 w) i := by
  obtain ⟨hN,hS,h₀,h₁⟩ := cf31COneTwoParent_readSlots31 w.val w.property
  rcases i with ⟨i,hi⟩
  change cf31COneTwoParentAt31 w.val i = _
  rcases i with a | (a | k)
  · have e : a = 0 := Fin.ext (by omega)
    subst a
    exact hN
  · have e : a = 0 := Fin.ext (by omega)
    subst a
    exact hS
  · rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
    · refine h₀.trans ?_
      apply Prod.ext
      · change -cf31COneTwoParentX31 w.val/2-cf31COneTwoParentD31 w.val/2 =
          cf31COneTwoParentRawGround31 (cf31COneTwoParentX31 w.val) (cf31COneTwoParentD31 w.val) 0
        unfold cf31COneTwoParentRawGround31
        have e : ((0:Fin 2).val : ℝ) = 0 := by norm_num
        rw [e]
        ring
      · rfl
    · refine h₁.trans ?_
      apply Prod.ext
      · change -cf31COneTwoParentX31 w.val/2+cf31COneTwoParentD31 w.val/2 =
          cf31COneTwoParentRawGround31 (cf31COneTwoParentX31 w.val) (cf31COneTwoParentD31 w.val) 1
        unfold cf31COneTwoParentRawGround31
        have e : ((1:Fin 2).val : ℝ) = 1 := by norm_num
        rw [e]
        ring
      · rfl

theorem cf31COneTwoGroundPairTriple_scale_pos31 (j : Fin 2)
    (w : cf31ARRTWOpenEllipsoidClosure31 0 2) (hD : cf31COneTwoParentD31 w.val < 1/2) :
    0 < cf31ARRTWActualChildScale31 (cf31ARRTWWholeRetained31 0 2) (cf31COneTwoTriple31 j)
      (Finset.subset_univ _) w.val := by
  let T := cf31COneTwoTriple31 j
  let B := cf31ARRTWWholeRetained31 0 2
  let r := cf31ARRTWActualChildScale31 B T (Finset.subset_univ _) w.val
  let p := cf31COneTwoTripleUpper31 j
  let g := cf31COneTwoTripleGround31 j
  let X := cf31COneTwoParentX31 w.val
  let H := cf31COneTwoParentH31 w.val
  let D := cf31COneTwoParentD31 w.val
  let s : ℝ := 2*(j.val:ℝ)-1
  have hs : s^2=1 := by
    change (2*(j.val:ℝ)-1)^2=1
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
    · norm_num
    · norm_num
  have Hgap : cf31COneTwoParentAt31 w.val cf31COneTwoUpper31 -
      cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 j) = (X-s*D/2,H) := by
    have ep := cf31COneTwoGroundPairTriple_parentRawRead31 j w p
    have eg := cf31COneTwoGroundPairTriple_parentRawRead31 j w g
    change cf31COneTwoParentAt31 w.val cf31COneTwoUpper31 = (X/2,H) at ep
    change cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 j) =
      (cf31COneTwoParentRawGround31 X D j,0) at eg
    rw [ep,eg]
    apply Prod.ext
    · change X/2-(-X/2+s*D/2) = X-s*D/2
      ring
    · exact sub_zero H
  have hn : X-s*D/2 ≠ 0 ∨ H ≠ 0 := cf31COneTwoGroundPair_parentNotTriple31 w hD s hs
  change 0 < r
  have hn' : 0 ≤ r := Real.sqrt_nonneg _
  apply lt_of_le_of_ne hn'
  intro e
  have hgap := cf31ARRTWActualChildGap_onClosure31 B T (Finset.subset_univ _) p g w.val w.property
  change cf31COneTwoParentAt31 w.val cf31COneTwoUpper31 -
    cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 j) = r • _ at hgap
  rw [Hgap,← e,zero_smul] at hgap
  rcases hn with h | h
  · exact h (congrArg Prod.fst hgap)
  · exact h (congrArg Prod.snd hgap)

theorem cf31COneTwoGroundPairTriple_nativeRead31 (j : Fin 2)
    (w : cf31ARRTWOpenEllipsoidClosure31 0 2) (hD : cf31COneTwoParentD31 w.val < 1/2)
    (i : ↥(cf31COneTwoTriple31 j).val) :
    (w.val (cf31COneTwoTriple31 j)).val i =
      cf31ARRTWClusterShape31 Finset.univ
        (cf31COneTwoGroundPairTriplePoints31 j (cf31COneTwoGroundPairParentRead31 w)) i := by
  have ef :
      cf31ARRTWActualChildInParent31 (cf31ARRTWWholeRetained31 0 2) (cf31COneTwoTriple31 j)
        (Finset.subset_univ _) w.val =
      cf31COneTwoGroundPairTriplePoints31 j (cf31COneTwoGroundPairParentRead31 w) :=
    funext (cf31COneTwoGroundPairTriple_parentRawRead31 j w)
  have h := cf31ARRTWRetainedChild_onClosure31 (cf31ARRTWWholeRetained31 0 2)
    (cf31COneTwoTriple31 j) (Finset.subset_univ _) i w.val w.property
    (cf31COneTwoGroundPairTriple_scale_pos31 j w hD)
  rw [ef] at h
  exact h.symm

theorem cf31COneTwoGroundPairTriple_eqOfScalar31 (j : Fin 2)
    (w z : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (hw : cf31COneTwoParentD31 w.val < 1/2) (hz : cf31COneTwoParentD31 z.val < 1/2)
    (e : cf31COneTwoGroundPairParentRead31 w = cf31COneTwoGroundPairParentRead31 z) :
    w.val (cf31COneTwoTriple31 j) = z.val (cf31COneTwoTriple31 j) := by
  apply Subtype.ext
  funext i
  calc
    _ = cf31ARRTWClusterShape31 Finset.univ
        (cf31COneTwoGroundPairTriplePoints31 j (cf31COneTwoGroundPairParentRead31 w)) i :=
      cf31COneTwoGroundPairTriple_nativeRead31 j w hw i
    _ = cf31ARRTWClusterShape31 Finset.univ
        (cf31COneTwoGroundPairTriplePoints31 j (cf31COneTwoGroundPairParentRead31 z)) i :=
      congrArg (fun q => cf31ARRTWClusterShape31 Finset.univ (cf31COneTwoGroundPairTriplePoints31 j q) i) e
    _ = _ := (cf31COneTwoGroundPairTriple_nativeRead31 j z hz i).symm

#print axioms cf31COneTwoGroundPairTriple_scale_pos31
#print axioms cf31COneTwoGroundPairTriple_nativeRead31
#print axioms cf31COneTwoGroundPairTriple_eqOfScalar31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
