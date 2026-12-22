import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleLocalPhase31

/-! The other graph edge, or any ground edge read in the original
whole factor with nonzero separation, uses the actual original
ground-offset and parent height. On the adjacent escaping face
H=0 with the offset nonzero, this is identically (1,0). -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31COneTwoWholeGroundEdge_read31 (G : Graph 0 2) (e : Slot 0 2) (j : Fin 2)
    (hj : G.dst e = .inr j) (w : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (hn : let u := cf31COneTwoParentDelta31 j (cf31COneTwoParentX31 w.val) (cf31COneTwoParentD31 w.val)
      let v := cf31COneTwoParentH31 w.val
      0 < u*u+v*v) :
    cf31ARRTWEdgePhase31 G e w.val =
      cf31COneTwoHarmonicGround31 (cf31COneTwoParentDelta31 j
        (cf31COneTwoParentX31 w.val) (cf31COneTwoParentD31 w.val)) (cf31COneTwoParentH31 w.val) := by
  let X := cf31COneTwoParentX31 w.val
  let D := cf31COneTwoParentD31 w.val
  let H := cf31COneTwoParentH31 w.val
  let δ := cf31COneTwoParentDelta31 j X D
  let T := cf31ARRTWWholeRetained31 0 2
  let a := cf31COneTwoGroundPairDirect31 j
  let d := cf31COneTwoGroundPairReflected31 j
  have ha : (cf31ARRTWPairSubset31 a).val ⊆ T.val := Finset.subset_univ _
  have hd : (cf31ARRTWPairSubset31 d).val ⊆ T.val := Finset.subset_univ _
  have hreal : (cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 j)).2 = 0 := by
    obtain ⟨_,h₀,h₁,_,_⟩ := cf31COneTwoParentAt_chamber31 w.val w.property
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact h₀
    · exact h₁
  have hBar := (cf31COneTwoParentAt_chamber31 w.val w.property).1
  have ea : cf31ARRTWActualChildInParent31 T (cf31ARRTWPairSubset31 a) ha w.val (cf31ARRTWPairFirst31 a) -
      cf31ARRTWActualChildInParent31 T (cf31ARRTWPairSubset31 a) ha w.val (cf31ARRTWPairSecond31 a) =
      (δ,H) := by
    change cf31COneTwoParentAt31 w.val cf31COneTwoUpper31 -
      cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 j) = (δ,H)
    apply Prod.ext
    · exact cf31COneTwoClosedParent_groundDelta31 j w.val
    · change H-(cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 j)).2=H
      rw [hreal,sub_zero]
  have ed : cf31ARRTWActualChildInParent31 T (cf31ARRTWPairSubset31 d) hd w.val (cf31ARRTWPairFirst31 d) -
      cf31ARRTWActualChildInParent31 T (cf31ARRTWPairSubset31 d) hd w.val (cf31ARRTWPairSecond31 d) =
      (δ,-H) := by
    change cf31COneTwoParentAt31 w.val cf31COneTwoLower31 -
      cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 j) = (δ,-H)
    rw [hBar]
    apply Prod.ext
    · exact cf31COneTwoClosedParent_groundDelta31 j w.val
    · change -H-(cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 j)).2 = -H
      rw [hreal,sub_zero]
  have hrd : 0 < radius (δ,-H) := by
    change 0 < δ*δ+(-H)*(-H)
    rw [neg_mul_neg]
    exact hn
  have xa := cf31COneTwoPairDirection_fromParent31 T a ha w.val w.property (by rw [ea]; exact hn)
  have xd := cf31COneTwoPairDirection_fromParent31 T d hd w.val w.property (by rw [ed]; exact hrd)
  rw [ea] at xa
  rw [ed] at xd
  obtain ⟨pa,pd⟩ := cf31COneTwoGroundPairs_select31 G e j hj
  unfold cf31ARRTWEdgePhase31
  rw [pa,pd]
  change cf31PhaseMul (cf31ARRTWPairDirection31 a (w.val (cf31ARRTWPairSubset31 a)))
    (bar (cf31ARRTWPairDirection31 d (w.val (cf31ARRTWPairSubset31 d)))) =
      cf31COneTwoHarmonicGround31 δ H
  unfold cf31COneTwoHarmonicGround31
  rw [xa,xd]

#print axioms cf31COneTwoWholeGroundEdge_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
