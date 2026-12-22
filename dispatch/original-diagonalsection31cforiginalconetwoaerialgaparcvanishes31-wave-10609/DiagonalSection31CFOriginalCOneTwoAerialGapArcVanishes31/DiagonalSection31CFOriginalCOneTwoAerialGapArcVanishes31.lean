import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairLabelledOutwardRow31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoAerialGapChartInverse31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoWholeGroundPhase31
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! The three open aerial-only faces of the same ordered ARRTW
C⁺₁,₂ have zero tangential original Codim one-form. The actual
source-labelled chart reads the two genuine nonzero horizontal
gaps; neither collapse scale nor target label is replaced. This
does not assign the flux of a different compactification. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open FaceCensus MeasureTheory Filter Topology

private theorem cf31COneTwoCodimGapPairs31 {G : Codim 0 2} (e : ↥G.arcs)
    (j : Fin 2) (he : e.val.2 = .inr j) :
    cf31A5CodimDirectPair31 e = cf31COneTwoGroundPairDirect31 j ∧
    cf31A5CodimReflectedPair31 e = cf31COneTwoGroundPairReflected31 j := by
  have hs : e.val.1 = (0:Fin (0+1)) := Fin.ext (by omega)
  constructor
  · apply Subtype.ext
    change ((.inl e.val.1 : CFDoubleLabels31 0 2), cf31A5CodimTargetLabel31 e) =
      (.inl (0:Fin 1),.inr (.inr j))
    rw [hs,cf31A5CodimTargetLabel31,he]
  · apply Subtype.ext
    change ((.inr (.inl e.val.1) : CFDoubleLabels31 0 2), cf31A5CodimTargetLabel31 e) =
      (.inr (.inl (0:Fin 1)),.inr (.inr j))
    rw [hs,cf31A5CodimTargetLabel31,he]

/-- The direct and reflected *retained pairs* of the original Codim
arc, computed in its whole original factor, have the same nonzero
horizontal displacement on any of the three aerial-gap components. -/
theorem cf31COneTwoAerialGapCodimPhase_one31 {G : Codim 0 2} (e : ↥G.arcs)
    (j : Fin 2) (he : e.val.2 = .inr j) (i : Fin 3)
    (w : cf31COneTwoAerialGapSource31 i) (hH : cf31COneTwoParentH31 w.val.val=0) :
    cf31ARRTWOriginalCodimPhase31 e w.val.val = (1,0) := by
  let T := cf31ARRTWWholeRetained31 0 2
  let s := cf31COneTwoGroundPairDirect31 j
  let t := cf31COneTwoGroundPairReflected31 j
  let δ := cf31COneTwoParentDelta31 j (cf31COneTwoParentX31 w.val.val)
    (cf31COneTwoParentD31 w.val.val)
  have hδ : δ ≠ 0 := cf31COneTwoAerialGap_nativeGroundGaps31 i w j
  have hr : 0 < radius (δ,(0:ℝ)) := by
    change 0 < δ*δ+(0:ℝ)*0
    rw [zero_mul,add_zero]
    exact mul_self_pos.mpr hδ
  have hs : (cf31ARRTWPairSubset31 s).val ⊆ T.val := Finset.subset_univ _
  have ht : (cf31ARRTWPairSubset31 t).val ⊆ T.val := Finset.subset_univ _
  obtain ⟨hBar,h₀,h₁,_,_⟩ := cf31COneTwoParentAt_chamber31 w.val.val w.val.property
  have hReal : (cf31COneTwoParentAt31 w.val.val (cf31COneTwoGround31 j)).2 = 0 := by
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
    · exact h₀
    · exact h₁
  have es : cf31ARRTWActualChildInParent31 T (cf31ARRTWPairSubset31 s) hs w.val.val
        (cf31ARRTWPairFirst31 s) -
      cf31ARRTWActualChildInParent31 T (cf31ARRTWPairSubset31 s) hs w.val.val
        (cf31ARRTWPairSecond31 s) = (δ,(0:ℝ)) := by
    change cf31COneTwoParentAt31 w.val.val cf31COneTwoUpper31 -
      cf31COneTwoParentAt31 w.val.val (cf31COneTwoGround31 j) = (δ,(0:ℝ))
    apply Prod.ext
    · exact cf31COneTwoClosedParent_groundDelta31 j w.val.val
    · change cf31COneTwoParentH31 w.val.val -
        (cf31COneTwoParentAt31 w.val.val (cf31COneTwoGround31 j)).2 = 0
      rw [hH,hReal,sub_zero]
  have et : cf31ARRTWActualChildInParent31 T (cf31ARRTWPairSubset31 t) ht w.val.val
        (cf31ARRTWPairFirst31 t) -
      cf31ARRTWActualChildInParent31 T (cf31ARRTWPairSubset31 t) ht w.val.val
        (cf31ARRTWPairSecond31 t) = (δ,(0:ℝ)) := by
    change cf31COneTwoParentAt31 w.val.val cf31COneTwoLower31 -
      cf31COneTwoParentAt31 w.val.val (cf31COneTwoGround31 j) = (δ,(0:ℝ))
    rw [hBar]
    apply Prod.ext
    · exact cf31COneTwoClosedParent_groundDelta31 j w.val.val
    · change -cf31COneTwoParentH31 w.val.val -
        (cf31COneTwoParentAt31 w.val.val (cf31COneTwoGround31 j)).2 = 0
      rw [hH,hReal,neg_zero,sub_zero]
  have a := cf31COneTwoPairDirection_fromParent31 T s hs w.val.val w.val.property
    (by rw [es]; exact hr)
  have b := cf31COneTwoPairDirection_fromParent31 T t ht w.val.val w.val.property
    (by rw [et]; exact hr)
  rw [es] at a
  rw [et] at b
  obtain ⟨ed,er⟩ := cf31COneTwoCodimGapPairs31 e j he
  unfold cf31ARRTWOriginalCodimPhase31
  rw [ed,er]
  change cf31PhaseMul (cf31ARRTWPairDirection31 s (w.val.val (cf31ARRTWPairSubset31 s)))
    (bar (cf31ARRTWPairDirection31 t (w.val.val (cf31ARRTWPairSubset31 t)))) = (1,0)
  rw [a,b]
  let z := cf31UnitPhase (δ,(0:ℝ))
  have hCircle : radius z = 1 := cf31UnitPhase_radius (δ,0) hr
  apply Prod.ext
  · change z.1*z.1-z.2*(-z.2) = 1
    rw [mul_neg,sub_neg_eq_add]
    exact hCircle
  · change z.2*z.1+z.1*(-z.2) = 0
    ring

def cf31COneTwoAerialGapBoundaryPoint31 (i : Fin 3) (a : ℝ)
    (ha : a ∈ cf31COneTwoAerialGapInterval31 i) : cf31COneTwoAerialGapSource31 i :=
  (cf31COneTwoAerialGapChartHomeomorph31 i).symm ⟨(a,(0:ℝ)),ha,le_rfl⟩

private theorem cf31COneTwoAerialGapBoundaryPoint_height31 (i : Fin 3) (a : ℝ)
    (ha : a ∈ cf31COneTwoAerialGapInterval31 i) :
    cf31COneTwoParentH31 (cf31COneTwoAerialGapBoundaryPoint31 i a ha).val.val = 0 :=
  (cf31COneTwoAerialGapChartBoundary_height31 i ⟨(a,(0:ℝ)),ha,le_rfl⟩).mpr rfl

theorem cf31COneTwoAerialGapBoundaryPoint_actualLabel31 (i : Fin 3) (a : ℝ)
    (ha : a ∈ cf31COneTwoAerialGapInterval31 i) :
    (cf31COneTwoAerialGapBoundaryPoint31 i a ha).val ∈
      cf31COneTwoLabelledOpenFace31 (cf31OriginalCOneTwoBoundary_equiv31 (.aerialGap i)) := by
  unfold cf31COneTwoLabelledOpenFace31
  rw [Equiv.symm_apply_apply]
  exact ⟨(cf31COneTwoAerialGapBoundaryPoint31 i a ha).property,
    cf31COneTwoAerialGapBoundaryPoint_height31 i a ha⟩

/-- The native boundary restriction is constant on the whole open
`a`-interval; the extension by zero is only outside this restriction. -/
def cf31COneTwoAerialGapArcPhase31 {G : Codim 0 2} (e : ↥G.arcs) (i : Fin 3) (a : ℝ) :
    ℝ × ℝ := by
  classical
  exact if ha : a ∈ cf31COneTwoAerialGapInterval31 i then
    cf31ARRTWOriginalCodimPhase31 e (cf31COneTwoAerialGapBoundaryPoint31 i a ha).val.val
  else (0,0)

theorem cf31COneTwoAerialGapArcPhase_one31 {G : Codim 0 2} (e : ↥G.arcs) (i : Fin 3) (a : ℝ)
    (ha : a ∈ cf31COneTwoAerialGapInterval31 i) :
    cf31COneTwoAerialGapArcPhase31 e i a = (1,0) := by
  classical
  unfold cf31COneTwoAerialGapArcPhase31
  rw [dif_pos ha]
  cases h : e.val.2 with
  | inl j =>
    have hs : j=e.val.1 := Fin.ext (by omega)
    exact False.elim ((G.proper e.val e.property) (h.trans (congrArg Sum.inl hs)))
  | inr j =>
    exact cf31COneTwoAerialGapCodimPhase_one31 e j h i
      (cf31COneTwoAerialGapBoundaryPoint31 i a ha)
      (cf31COneTwoAerialGapBoundaryPoint_height31 i a ha)

def cf31COneTwoAerialGapArcOpenDensity31 {G : Codim 0 2} (e : ↥G.arcs) (i : Fin 3)
    (a : ℝ) : ℝ :=
  cf31CircleForm (cf31COneTwoAerialGapArcPhase31 e i a)
    (deriv (fun x => (cf31COneTwoAerialGapArcPhase31 e i x).1) a,
     deriv (fun x => (cf31COneTwoAerialGapArcPhase31 e i x).2) a) / (2*Real.pi)

theorem cf31COneTwoAerialGapArcOpenDensity_zero31 {G : Codim 0 2} (e : ↥G.arcs) (i : Fin 3)
    (a : ℝ) (ha : a ∈ cf31COneTwoAerialGapInterval31 i) :
    cf31COneTwoAerialGapArcOpenDensity31 e i a = 0 := by
  have hm := (cf31COneTwoAerialGapInterval_isOpen31 i).mem_nhds ha
  have h₁ : (fun x => (cf31COneTwoAerialGapArcPhase31 e i x).1) =ᶠ[𝓝 a] (fun _ => (1:ℝ)) :=
    Filter.Eventually.mono hm (fun x hx => congrArg Prod.fst (cf31COneTwoAerialGapArcPhase_one31 e i x hx))
  have h₂ : (fun x => (cf31COneTwoAerialGapArcPhase31 e i x).2) =ᶠ[nhds a] (fun _ => (0:ℝ)) :=
    Filter.Eventually.mono hm (fun x hx => congrArg Prod.snd (cf31COneTwoAerialGapArcPhase_one31 e i x hx))
  have d₁ := (hasDerivAt_const a (1:ℝ)).congr_of_eventuallyEq h₁
  have d₂ := (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq h₂
  unfold cf31COneTwoAerialGapArcOpenDensity31
  rw [d₁.deriv,d₂.deriv]
  simp only [cf31CircleForm,mul_zero,sub_zero,zero_div]

theorem cf31COneTwoAerialGapArcOpenIntegral_zero31 {G : Codim 0 2} (e : ↥G.arcs) (i : Fin 3) :
    (∫ a in cf31COneTwoAerialGapInterval31 i, cf31COneTwoAerialGapArcOpenDensity31 e i a) = 0 := by
  calc
    _ = ∫ _ in cf31COneTwoAerialGapInterval31 i, (0:ℝ) :=
      MeasureTheory.setIntegral_congr_fun (cf31COneTwoAerialGapInterval_isOpen31 i).measurableSet
        (fun a ha => cf31COneTwoAerialGapArcOpenDensity_zero31 e i a ha)
    _ = 0 := MeasureTheory.integral_zero ℝ ℝ

#print axioms cf31COneTwoAerialGapCodimPhase_one31
#print axioms cf31COneTwoAerialGapBoundaryPoint_actualLabel31
#print axioms cf31COneTwoAerialGapArcPhase_one31
#print axioms cf31COneTwoAerialGapArcOpenDensity_zero31
#print axioms cf31COneTwoAerialGapArcOpenIntegral_zero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
