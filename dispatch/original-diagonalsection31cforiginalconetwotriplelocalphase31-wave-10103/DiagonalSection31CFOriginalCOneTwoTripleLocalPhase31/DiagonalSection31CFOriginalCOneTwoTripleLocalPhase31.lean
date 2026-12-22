import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoClosedTripleHalfEllipse31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhase31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildScaleRead31
import HigherReconstruction.DiagonalSection31CFPrintedEdgePhaseAffine31
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Read the actual retained direct and reflected pair factors of the
same original edge targeting either ground slot. Inside the labelled
triple this read involves its normalized direction, not division by
the radius of that collapsing triple. For the other ground target it
is read in the literal whole factor with a nonzero separation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31COneTwoPairDirection_fromParent31
    (B : CF31ARRTWRetainedSubset31 0 2) (p : CFDoubleOpenPair31 0 2)
    (h : (cf31ARRTWPairSubset31 p).val ⊆ B.val)
    (w : CF31ARRTWEllipsoidProduct31 0 2) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2)
    (hgap : 0 < radius (cf31ARRTWActualChildInParent31 B (cf31ARRTWPairSubset31 p) h w
      (cf31ARRTWPairFirst31 p) -
      cf31ARRTWActualChildInParent31 B (cf31ARRTWPairSubset31 p) h w (cf31ARRTWPairSecond31 p))) :
    cf31ARRTWPairDirection31 p (w (cf31ARRTWPairSubset31 p)) =
      cf31UnitPhase (cf31ARRTWActualChildInParent31 B (cf31ARRTWPairSubset31 p) h w
        (cf31ARRTWPairFirst31 p) -
        cf31ARRTWActualChildInParent31 B (cf31ARRTWPairSubset31 p) h w (cf31ARRTWPairSecond31 p)) := by
  let S := cf31ARRTWPairSubset31 p
  let i := cf31ARRTWPairFirst31 p
  let j := cf31ARRTWPairSecond31 p
  let r := cf31ARRTWActualChildScale31 B S h w
  let x := cf31ARRTWActualChildInParent31 B S h w i - cf31ARRTWActualChildInParent31 B S h w j
  have e : x = r • cf31ARRTWPairGap31 p (w S) :=
    cf31ARRTWActualChildGap_onClosure31 B S h i j w hw
  have hr : 0 < radius x := hgap
  have er : r ≠ 0 := by
    intro hz
    rw [e,hz,zero_smul] at hr
    exact (not_lt_of_ge (show radius ((0:ℝ),0) ≤ 0 by norm_num [radius])) hr
  have hn : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 < radius (cf31ARRTWPairGap31 p (w S)) := by
    rw [cf31ARRTWPairGap_radius31]
    norm_num
  rw [cf31ARRTWPairDirection_unit31]
  exact ((congrArg cf31UnitPhase e).trans
    (cf31UnitPhase_pos_smul r (lt_of_le_of_ne hn (Ne.symm er)) _ hs)).symm

def cf31COneTwoGroundPairDirect31 (j : Fin 2) : CFDoubleOpenPair31 0 2 :=
  ⟨(cf31COneTwoUpper31,cf31COneTwoGround31 j),by
    intro h
    change (.inl (0:Fin 1) : CFDoubleLabels31 0 2) = .inr (.inr j) at h
    cases h⟩

def cf31COneTwoGroundPairReflected31 (j : Fin 2) : CFDoubleOpenPair31 0 2 :=
  ⟨(cf31COneTwoLower31,cf31COneTwoGround31 j),by
    intro h
    change (.inr (.inl (0:Fin 1)) : CFDoubleLabels31 0 2) = .inr (.inr j) at h
    cases Sum.inr.inj h⟩

theorem cf31COneTwoGroundPairs_select31 (G : Graph 0 2) (e : Slot 0 2) (j : Fin 2)
    (hj : G.dst e = .inr j) :
    cf31DoublePhaseDirectPair G e = cf31COneTwoGroundPairDirect31 j ∧
      cf31DoublePhaseReflectedPair G e = cf31COneTwoGroundPairReflected31 j := by
  have hs : G.src e = 0 := Fin.ext (by omega)
  constructor
  · apply Subtype.ext
    change ((.inl (G.src e) : CFDoubleLabels31 0 2), cf31DoublePhaseTargetLabel G e) =
      (cf31COneTwoUpper31, cf31COneTwoGround31 j)
    simp [cf31DoublePhaseTargetLabel,hj,hs,cf31COneTwoUpper31,cf31COneTwoGround31]
  · apply Subtype.ext
    change ((.inr (.inl (G.src e)) : CFDoubleLabels31 0 2), cf31DoublePhaseTargetLabel G e) =
      (cf31COneTwoLower31, cf31COneTwoGround31 j)
    simp [cf31DoublePhaseTargetLabel,hj,hs,cf31COneTwoLower31,cf31COneTwoGround31]

def cf31COneTwoHarmonicGround31 (u v : ℝ) : ℝ × ℝ :=
  cf31PhaseMul (cf31UnitPhase (u,v)) (bar (cf31UnitPhase (u,-v)))

theorem cf31COneTwoTripleGroundEdge_read31 (G : Graph 0 2) (e : Slot 0 2) (j : Fin 2)
    (hj : G.dst e = .inr j) (w : cf31ARRTWOpenEllipsoidClosure31 0 2) :
    let p := cf31COneTwoTripleDirection31 j w.val
    cf31ARRTWEdgePhase31 G e w.val = cf31COneTwoHarmonicGround31 p.1 p.2 := by
  intro p
  let T := cf31COneTwoTriple31 j
  let a := cf31COneTwoGroundPairDirect31 j
  let d := cf31COneTwoGroundPairReflected31 j
  have ha : (cf31ARRTWPairSubset31 a).val ⊆ T.val := by
    intro x hx
    change x ∈ ({cf31COneTwoUpper31,cf31COneTwoGround31 j} : Finset (CFDoubleLabels31 0 2)) at hx
    change x ∈ ({cf31COneTwoUpper31,cf31COneTwoLower31,cf31COneTwoGround31 j} :
      Finset (CFDoubleLabels31 0 2))
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    exact hx.elim Or.inl (fun h => Or.inr (Or.inr h))
  have hd : (cf31ARRTWPairSubset31 d).val ⊆ T.val := by
    intro x hx
    change x ∈ ({cf31COneTwoLower31,cf31COneTwoGround31 j} : Finset (CFDoubleLabels31 0 2)) at hx
    change x ∈ ({cf31COneTwoUpper31,cf31COneTwoLower31,cf31COneTwoGround31 j} :
      Finset (CFDoubleLabels31 0 2))
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    exact Or.inr hx
  obtain ⟨hN,hS,hG⟩ := cf31COneTwoTripleDirection_slots31 j w.val w.property
  have ea : cf31ARRTWActualChildInParent31 T (cf31ARRTWPairSubset31 a) ha w.val (cf31ARRTWPairFirst31 a) -
      cf31ARRTWActualChildInParent31 T (cf31ARRTWPairSubset31 a) ha w.val (cf31ARRTWPairSecond31 a) = p := by
    change (w.val T).val (cf31COneTwoTripleUpper31 j) -
      (w.val T).val (cf31COneTwoTripleGround31 j) = p
    rw [hN,hG]
    apply Prod.ext
    · change p.1/3-(-2*p.1/3)=p.1
      ring
    · exact sub_zero _
  have ed : cf31ARRTWActualChildInParent31 T (cf31ARRTWPairSubset31 d) hd w.val (cf31ARRTWPairFirst31 d) -
      cf31ARRTWActualChildInParent31 T (cf31ARRTWPairSubset31 d) hd w.val (cf31ARRTWPairSecond31 d) =
      (p.1,-p.2) := by
    change (w.val T).val (cf31COneTwoTripleLower31 j) -
      (w.val T).val (cf31COneTwoTripleGround31 j) = (p.1,-p.2)
    rw [hS,hG]
    apply Prod.ext
    · change p.1/3-(-2*p.1/3)=p.1
      ring
    · exact sub_zero _
  have hm : (2/3:ℝ)*p.1^2+2*p.2^2=1 := cf31COneTwoTripleDirection_moment31 j w.val w.property
  have hr : 0 < radius p := by
    change 0 < p.1*p.1+p.2*p.2
    nlinarith only [hm,sq_nonneg p.1,sq_nonneg p.2]
  have hrd : 0 < radius (p.1,-p.2) := by
    change 0 < p.1*p.1+(-p.2)*(-p.2)
    rw [neg_mul_neg]
    exact hr
  have xa := cf31COneTwoPairDirection_fromParent31 T a ha w.val w.property (by rw [ea]; exact hr)
  have xd := cf31COneTwoPairDirection_fromParent31 T d hd w.val w.property (by rw [ed]; exact hrd)
  rw [ea] at xa
  rw [ed] at xd
  obtain ⟨pa,pd⟩ := cf31COneTwoGroundPairs_select31 G e j hj
  unfold cf31ARRTWEdgePhase31
  rw [pa,pd]
  change cf31PhaseMul (cf31ARRTWPairDirection31 a (w.val (cf31ARRTWPairSubset31 a)))
    (bar (cf31ARRTWPairDirection31 d (w.val (cf31ARRTWPairSubset31 d)))) =
      cf31COneTwoHarmonicGround31 p.1 p.2
  unfold cf31COneTwoHarmonicGround31
  rw [xa,xd]

#print axioms cf31COneTwoPairDirection_fromParent31
#print axioms cf31COneTwoTripleGroundEdge_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
