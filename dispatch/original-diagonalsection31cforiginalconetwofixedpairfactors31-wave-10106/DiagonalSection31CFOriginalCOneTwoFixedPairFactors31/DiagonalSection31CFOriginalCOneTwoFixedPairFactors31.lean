import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoWholeParent31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWPairEllipsoidDirection31
import Mathlib.Tactic.Ring

/-! The two independent pair factors whose directions do not require a
blow-up. They are fixed on the whole original four-label closure, even
when both of their whole-factor lengths are zero. This step is used in
checking that only the two retained invariant triple factors need to
be adjoined to the common spherical parent. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoVerticalPair31 : CFDoubleOpenPair31 0 2 :=
  ⟨(cf31COneTwoUpper31,cf31COneTwoLower31),by decide⟩

def cf31COneTwoGroundPair31 : CFDoubleOpenPair31 0 2 :=
  ⟨(cf31COneTwoGround31 1,cf31COneTwoGround31 0),by decide⟩

private theorem cf31COneTwoPairDirection_constClosure31 (p : CFDoubleOpenPair31 0 2)
    (v : ℝ × ℝ)
    (h : ∀ U : CFConfPlus31 ℝ 0 2, cf31UnitPhase (cf31DoubleOpenGap U p) = v)
    (w : CF31ARRTWEllipsoidProduct31 0 2) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) :
    cf31ARRTWPairDirection31 p (w (cf31ARRTWPairSubset31 p)) = v := by
  let S := cf31ARRTWPairSubset31 p
  let X := CF31ARRTWEllipsoidProduct31 0 2
  let F (z : X) := cf31ARRTWPairDirection31 p (z S)
  have hv : Continuous (fun z : CF31ARRTWEllipsoid (↥S.val) => z.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  have H (i : ↥S.val) : Continuous (fun z : X => (z S).val i) :=
    (continuous_apply i).comp (hv.comp (continuous_apply S))
  have hf : Continuous F := by
    change Continuous (fun z : X =>
      ((((z S).val (cf31ARRTWPairFirst31 p)).1 - ((z S).val (cf31ARRTWPairSecond31 p)).1) /
          Real.sqrt 2,
       (((z S).val (cf31ARRTWPairFirst31 p)).2 - ((z S).val (cf31ARRTWPairSecond31 p)).2) /
          Real.sqrt 2))
    exact (((H _).fst.sub (H _).fst).div_const _).prodMk
      (((H _).snd.sub (H _).snd).div_const _)
  have hA : Set.range (cf31ARRTWOpenEllipsoid31 (b:=0) (m:=2)) ⊆ {z : X | F z = v} := by
    rintro _ ⟨U,rfl⟩
    exact (cf31ARRTWOpenPairDirection31 U p).trans (h U)
  exact closure_minimal hA (isClosed_eq hf continuous_const) hw

private theorem cf31COneTwoUnitPosAxis31 (t : ℝ) (ht : 0 < t) :
    cf31UnitPhase (t,0) = (1,0) ∧ cf31UnitPhase (0,t) = (0,1) := by
  have h₀ : radius ((t,0) : ℝ × ℝ) = t^2 := by
    change t*t+0*0 = t^2
    ring
  have h₁ : radius ((0,t) : ℝ × ℝ) = t^2 := by
    change 0*0+t*t = t^2
    ring
  constructor
  · unfold cf31UnitPhase
    rw [h₀,Real.sqrt_sq ht.le]
    exact Prod.ext (div_self ht.ne') (zero_div t)
  · unfold cf31UnitPhase
    rw [h₁,Real.sqrt_sq ht.le]
    exact Prod.ext (zero_div t) (div_self ht.ne')

theorem cf31COneTwoVerticalDirection31 (w : CF31ARRTWEllipsoidProduct31 0 2)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) :
    cf31ARRTWPairDirection31 cf31COneTwoVerticalPair31
      (w (cf31ARRTWPairSubset31 cf31COneTwoVerticalPair31)) = (0,1) := by
  refine cf31COneTwoPairDirection_constClosure31 _ _ ?_ w hw
  intro U
  have e : cf31DoubleOpenGap U cf31COneTwoVerticalPair31 =
      (0,(U.air 0).2+(U.air 0).2) := by
    apply Prod.ext
    · change (U.air 0).1-(U.air 0).1 = 0
      exact sub_self _
    · change (U.air 0).2-(-(U.air 0).2) = (U.air 0).2+(U.air 0).2
      exact sub_neg_eq_add _ _
  rw [e]
  exact (cf31COneTwoUnitPosAxis31 _ (add_pos (U.positive 0) (U.positive 0))).2

theorem cf31COneTwoGroundDirection31 (w : CF31ARRTWEllipsoidProduct31 0 2)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) :
    cf31ARRTWPairDirection31 cf31COneTwoGroundPair31
      (w (cf31ARRTWPairSubset31 cf31COneTwoGroundPair31)) = (1,0) := by
  refine cf31COneTwoPairDirection_constClosure31 _ _ ?_ w hw
  intro U
  have e : cf31DoubleOpenGap U cf31COneTwoGroundPair31 = (U.real 1-U.real 0,0) := by
    apply Prod.ext
    · rfl
    · exact sub_self (0:ℝ)
  rw [e]
  exact (cf31COneTwoUnitPosAxis31 _ (sub_pos.mpr (U.ordered (show (0 : Fin 2) < 1 by decide)))).1

#print axioms cf31COneTwoVerticalDirection31
#print axioms cf31COneTwoGroundDirection31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
