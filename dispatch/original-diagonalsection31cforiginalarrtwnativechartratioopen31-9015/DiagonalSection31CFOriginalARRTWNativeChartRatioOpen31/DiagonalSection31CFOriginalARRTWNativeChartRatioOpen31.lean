import HigherReconstruction.DiagonalSection31CFOriginalARRTWNativeChartEuclideanRatioSix31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildScaleRead31

/-! The actual original compactification chart inequality (6), on the
same retained-factor product, with Euclidean complex modulus. The denominator uses two original
sibling centers in the same parent; its nonzero locus is open.
On that locus the positive-threshold chart condition is open and
includes an actual zero-radius center. No chart-atlas conclusion
from these local conditions alone. -/
noncomputable section
open scoped BigOperators Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalChildCenterIn_continuous31 (B : CF31ARRTWRetainedSubset31 b n)
    (S : Finset (CFDoubleLabels31 b n)) (hSB : S ⊆ B.val) :
    Continuous (cf31ARRTWChildCenterIn31 B S hSB) := by
  let X := CF31ARRTWEllipsoidProduct31 b n
  let Z (w : X) (i : ↥S) := (w B).val ⟨i.val,hSB i.property⟩
  have hval : Continuous (fun v : CF31ARRTWEllipsoid (↥B.val) => v.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  have hZ (i : ↥S) : Continuous (fun w : X => Z w i) :=
    (continuous_apply ⟨i.val,hSB i.property⟩).comp (hval.comp (continuous_apply B))
  have h₁ : Continuous (fun w : X => (cf31ARRTWChildCenterIn31 B S hSB w).1) :=
    (continuous_finset_sum (Finset.univ : Finset (↥S)) (fun i _ => (hZ i).fst)).div_const _
  have h₂ : Continuous (fun w : X => (cf31ARRTWChildCenterIn31 B S hSB w).2) :=
    (continuous_finset_sum (Finset.univ : Finset (↥S)) (fun i _ => (hZ i).snd)).div_const _
  exact h₁.prodMk h₂

def cf31ARRTWChartRatio6SiblingGap31 (P B : CF31ARRTWRetainedSubset31 b n) (hBP : B.val ⊆ P.val)
    (D : Finset (CFDoubleLabels31 b n)) (hDP : D ⊆ P.val) (w : CF31ARRTWEllipsoidProduct31 b n) :
    ℝ × ℝ :=
  cf31ARRTWChildCenterIn31 P D hDP w - cf31ARRTWChildCenterIn31 P B.val hBP w

def cf31ARRTWChartRatio6Native31 (P B : CF31ARRTWRetainedSubset31 b n) (hBP : B.val ⊆ P.val)
    (C D : Finset (CFDoubleLabels31 b n)) (hCB : C ⊆ B.val) (hDP : D ⊆ P.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) : ℝ :=
  cf31ARRTWActualChildScale31 P B hBP w * cf31ARRTWComplexModulus31 (cf31ARRTWChildCenterIn31 B C hCB w) /
    cf31ARRTWComplexModulus31 (cf31ARRTWChartRatio6SiblingGap31 P B hBP D hDP w)

theorem cf31ARRTWChartRatio6Native_openCondition31
    (P B : CF31ARRTWRetainedSubset31 b n) (hBP : B.val ⊆ P.val)
    (C D : Finset (CFDoubleLabels31 b n)) (hCB : C ⊆ B.val) (hDP : D ⊆ P.val) (c : ℝ) :
    IsOpen {w | cf31ARRTWChartRatio6SiblingGap31 P B hBP D hDP w ≠ 0 ∧
      cf31ARRTWChartRatio6Native31 P B hBP C D hCB hDP w < c} := by
  let X := CF31ARRTWEllipsoidProduct31 b n
  let g : X → ℝ × ℝ := cf31ARRTWChartRatio6SiblingGap31 P B hBP D hDP
  let f : X → ℝ := cf31ARRTWChartRatio6Native31 P B hBP C D hCB hDP
  let O : Set X := {w | g w ≠ 0}
  have hg : Continuous g := (cf31ARRTWOriginalChildCenterIn_continuous31 P D hDP).sub
    (cf31ARRTWOriginalChildCenterIn_continuous31 P B.val hBP)
  have hO : IsOpen O := (isClosed_eq hg continuous_const).isOpen_compl
  have hnum : Continuous (fun w : X => cf31ARRTWActualChildScale31 P B hBP w *
      cf31ARRTWComplexModulus31 (cf31ARRTWChildCenterIn31 B C hCB w)) :=
    (cf31ARRTWActualChildScale_continuous31 P B hBP).mul
      (cf31ARRTWComplexModulus_continuous31.comp
        (cf31ARRTWOriginalChildCenterIn_continuous31 B C hCB))
  have hf : ContinuousOn f O := hnum.continuousOn.div
    (cf31ARRTWComplexModulus_continuous31.comp hg).continuousOn
    (fun w (hw : w ∈ O) => (cf31ARRTWComplexModulus_pos31 (g w) hw).ne')
  exact hf.isOpen_inter_preimage hO isOpen_Iio

theorem cf31ARRTWChartRatio6Native_center31
    (P B : CF31ARRTWRetainedSubset31 b n) (hBP : B.val ⊆ P.val)
    (C D : Finset (CFDoubleLabels31 b n)) (hCB : C ⊆ B.val) (hDP : D ⊆ P.val)
    (w : CF31ARRTWEllipsoidProduct31 b n)
    (h : cf31ARRTWActualChildScale31 P B hBP w = 0) (c : ℝ) (hc : 0 < c) :
    cf31ARRTWChartRatio6Native31 P B hBP C D hCB hDP w < c := by
  unfold cf31ARRTWChartRatio6Native31
  rw [h,zero_mul,zero_div]
  exact hc

#print axioms cf31ARRTWOriginalChildCenterIn_continuous31
#print axioms cf31ARRTWChartRatio6Native_openCondition31
#print axioms cf31ARRTWChartRatio6Native_center31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
