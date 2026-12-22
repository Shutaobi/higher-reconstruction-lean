import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildGapOpen31
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The same child-radius/parent-gap equation on the actual canonical
closure, with no positivity requirement. The exact continuous scale
can then be read by division by a nonzero child-coordinate gap, never
by division by the collapsing radius. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

private theorem cf31ARRTWGapEval_continuous31 (B : CF31ARRTWRetainedSubset31 b n) (i : ↥B.val) :
    Continuous (fun w : CF31ARRTWEllipsoidProduct31 b n => (w B).val i) := by
  have hval : Continuous (fun v : CF31ARRTWEllipsoid (↥B.val) => v.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  exact (continuous_apply i).comp (hval.comp (continuous_apply B))

theorem cf31ARRTWActualChildScale_continuous31 (B S : CF31ARRTWRetainedSubset31 b n)
    (hSB : S.val ⊆ B.val) : Continuous (cf31ARRTWActualChildScale31 B S hSB) := by
  let X := CF31ARRTWEllipsoidProduct31 b n
  let V := ↥S.val
  let p (w : X) (i : V) := cf31ARRTWActualChildInParent31 B S hSB w i
  let c (w : X) := cf31ARRTWClusterCenter31 Finset.univ (p w)
  let d (w : X) (i : V) := p w i-c w
  have hp (i : V) : Continuous (fun w : X => p w i) :=
    cf31ARRTWGapEval_continuous31 B ⟨i.val,hSB i.property⟩
  have h₁ : Continuous (fun w : X => (c w).1) :=
    (continuous_finset_sum (Finset.univ : Finset V) (fun i _ => (hp i).fst)).div_const _
  have h₂ : Continuous (fun w : X => (c w).2) :=
    (continuous_finset_sum (Finset.univ : Finset V) (fun i _ => (hp i).snd)).div_const _
  have hc : Continuous c := h₁.prodMk h₂
  have hd (i : V) : Continuous (fun w : X => d w i) := (hp i).sub hc
  exact Real.continuous_sqrt.comp (continuous_finset_sum (Finset.univ : Finset V) (fun i _ =>
    ((hd i).fst.pow 2).add ((hd i).snd.pow 2)))

theorem cf31ARRTWActualChildGap_onClosure31 (B S : CF31ARRTWRetainedSubset31 b n)
    (hSB : S.val ⊆ B.val) (i j : ↥S.val) (w : CF31ARRTWEllipsoidProduct31 b n)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n) :
    cf31ARRTWActualChildInParent31 B S hSB w i - cf31ARRTWActualChildInParent31 B S hSB w j =
      cf31ARRTWActualChildScale31 B S hSB w • ((w S).val i-(w S).val j) := by
  let X := CF31ARRTWEllipsoidProduct31 b n
  let F (w : X) := cf31ARRTWActualChildInParent31 B S hSB w i - cf31ARRTWActualChildInParent31 B S hSB w j
  let H (w : X) := cf31ARRTWActualChildScale31 B S hSB w • ((w S).val i-(w S).val j)
  have hF : Continuous F := (cf31ARRTWGapEval_continuous31 B ⟨i.val,hSB i.property⟩).sub
    (cf31ARRTWGapEval_continuous31 B ⟨j.val,hSB j.property⟩)
  have hH : Continuous H := (cf31ARRTWActualChildScale_continuous31 B S hSB).smul
    ((cf31ARRTWGapEval_continuous31 S i).sub (cf31ARRTWGapEval_continuous31 S j))
  have hinc : Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=n)) ⊆ {w : X | F w = H w} := by
    rintro v ⟨U,hU⟩
    subst v
    exact cf31ARRTWActualChildGap_open31 B S hSB i j U
  exact closure_minimal hinc (isClosed_eq hF hH) hw

theorem cf31ARRTWActualChildScale_componentRead31 (B S : CF31ARRTWRetainedSubset31 b n)
    (hSB : S.val ⊆ B.val) (i j : ↥S.val) (w : CF31ARRTWEllipsoidProduct31 b n)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n) :
    let g := cf31ARRTWActualChildInParent31 B S hSB w i - cf31ARRTWActualChildInParent31 B S hSB w j
    let q := (w S).val i - (w S).val j
    (q.1 ≠ 0 → cf31ARRTWActualChildScale31 B S hSB w = g.1 / q.1) ∧
      (q.2 ≠ 0 → cf31ARRTWActualChildScale31 B S hSB w = g.2 / q.2) := by
  intro g q
  have h : g = cf31ARRTWActualChildScale31 B S hSB w • q :=
    cf31ARRTWActualChildGap_onClosure31 B S hSB i j w hw
  constructor
  · intro e
    exact (eq_div_iff e).mpr (congrArg Prod.fst h).symm
  · intro e
    exact (eq_div_iff e).mpr (congrArg Prod.snd h).symm

#print axioms cf31ARRTWActualChildScale_continuous31
#print axioms cf31ARRTWActualChildGap_onClosure31
#print axioms cf31ARRTWActualChildScale_componentRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
