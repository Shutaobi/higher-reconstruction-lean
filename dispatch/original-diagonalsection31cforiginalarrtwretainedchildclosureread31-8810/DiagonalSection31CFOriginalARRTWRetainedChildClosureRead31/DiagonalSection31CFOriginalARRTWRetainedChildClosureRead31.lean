import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedChildOpenRead31
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The exact arbitrary-size child read remains true at a canonical
boundary configuration whenever the child still has positive radius
in its parent. This is a compatibility of the actual all-subset
closure; no choice of corner chart or ambient differentiable lift. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWRetainedChild_onClosure31 (B S : CF31ARRTWRetainedSubset31 b n)
    (hSB : S.val ⊆ B.val) (j : ↥S.val) (w : CF31ARRTWEllipsoidProduct31 b n)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (hrw : 0 < cf31ARRTWClusterRadius31 Finset.univ (cf31ARRTWActualChildInParent31 B S hSB w)) :
    cf31ARRTWClusterShape31 Finset.univ (cf31ARRTWActualChildInParent31 B S hSB w) j =
      (w S).val j := by
  let X := CF31ARRTWEllipsoidProduct31 b n
  let J := ↥S.val
  let p (w : X) (i : J) := cf31ARRTWActualChildInParent31 B S hSB w i
  let c (w : X) := cf31ARRTWClusterCenter31 Finset.univ (p w)
  let d (w : X) (i : J) := p w i - c w
  let r (w : X) := cf31ARRTWClusterRadius31 Finset.univ (p w)
  let O : Set X := {w | 0 < r w}
  let A : Set X := Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=n))
  let F (w : X) := cf31ARRTWClusterShape31 Finset.univ (p w) j
  let H (w : X) := (w S).val j
  have ev (T : CF31ARRTWRetainedSubset31 b n) (i : ↥T.val) :
      Continuous (fun w : X => (w T).val i) := by
    have hval : Continuous (fun v : CF31ARRTWEllipsoid (↥T.val) => v.val) :=
      by
        unfold cf31ARRTWEllipsoidTopology31
        exact continuous_induced_dom
    exact (continuous_apply i).comp (hval.comp (continuous_apply T))
  have hp (i : J) : Continuous (fun w : X => p w i) := ev B ⟨i.val,hSB i.property⟩
  have hc₁ : Continuous (fun w : X => (c w).1) :=
    (continuous_finset_sum (Finset.univ : Finset J) (fun i _ => (hp i).fst)).div_const
      ((Finset.univ : Finset J).card : ℝ)
  have hc₂ : Continuous (fun w : X => (c w).2) :=
    (continuous_finset_sum (Finset.univ : Finset J) (fun i _ => (hp i).snd)).div_const
      ((Finset.univ : Finset J).card : ℝ)
  have hc : Continuous c := hc₁.prodMk hc₂
  have hd (i : J) : Continuous (fun w : X => d w i) := (hp i).sub hc
  have hr : Continuous r := Real.continuous_sqrt.comp
    (continuous_finset_sum (Finset.univ : Finset J) (fun i _ =>
      ((hd i).fst.pow 2).add ((hd i).snd.pow 2)))
  have hO : IsOpen O := isOpen_Ioi.preimage hr
  have hn (w : X) (hw : w ∈ O) : r w ≠ 0 := (show 0 < r w from hw).ne'
  have hF : ContinuousOn F O := by
    have eq : F = fun w => ((d w j).1 / r w, (d w j).2 / r w) := by
      funext w
      apply Prod.ext
      · change (r w)⁻¹ * (d w j).1 = (d w j).1 / r w
        exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
      · change (r w)⁻¹ * (d w j).2 = (d w j).2 / r w
        exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
    rw [eq]
    exact ((hd j).fst.continuousOn.div hr.continuousOn hn).prodMk
      ((hd j).snd.continuousOn.div hr.continuousOn hn)
  have hH : Continuous H := ev S j
  have eq : Set.EqOn F H (O ∩ A) := by
    rintro v ⟨_,U,hU⟩
    subst v
    exact cf31ARRTWActualChildInParent_openRead31 U B S hSB j
  have e : Set.EqOn F H (O ∩ closure A) :=
    eq.of_subset_closure (hF.mono Set.inter_subset_left) hH.continuousOn
      (fun _ hz => ⟨hz.1,subset_closure hz.2⟩) (fun _ hz => hO.inter_closure hz)
  exact e (show w ∈ O ∩ closure A from ⟨hrw,hw⟩)

#print axioms cf31ARRTWRetainedChild_onClosure31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
