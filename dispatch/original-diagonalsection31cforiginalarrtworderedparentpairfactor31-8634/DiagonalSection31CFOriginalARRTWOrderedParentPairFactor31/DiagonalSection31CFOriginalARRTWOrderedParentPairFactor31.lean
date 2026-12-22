import HigherReconstruction.DiagonalSection31CFOriginalARRTWOrderedParentGap31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhaseLocal31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWPairPointRead31
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual normalized projection between two factors of the same
original ARRTW closure. A retained factor B can be used wherever the
two specified labels separate in B. No positive collapsing scale in
a larger chart is needed at the boundary. This is not smoothness of
the product closure or a construction of an ambient corner chart. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open Filter Topology
variable {b n : ℕ}

theorem cf31ARRTWOrderedParentDirection_onClosure31 (p : CFDoubleOpenPair31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (hi : p.val.1 ∈ B.val) (hj : p.val.2 ∈ B.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (hpos : 0 < radius (cf31ARRTWOrderedParentGap31 p B hi hj w)) :
    cf31ARRTWPairDirection31 p (w (cf31ARRTWPairSubset31 p)) =
      cf31UnitPhase (cf31ARRTWOrderedParentGap31 p B hi hj w) := by
  let Y := CF31ARRTWEllipsoidProduct31 b n
  let a : Y → ℝ × ℝ := cf31ARRTWOrderedParentGap31 p B hi hj
  let O : Set Y := {z | 0 < radius (a z)}
  let S : Set Y := Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=n))
  let F : Y → ℝ × ℝ := fun z => cf31ARRTWPairDirection31 p (z (cf31ARRTWPairSubset31 p))
  let H : Y → ℝ × ℝ := fun z => cf31UnitPhase (a z)
  have ha : Continuous a := cf31ARRTWOrderedParentGap_continuous31 p B hi hj
  have hr : Continuous (fun z : Y => radius (a z)) :=
    (ha.fst.mul ha.fst).add (ha.snd.mul ha.snd)
  have hO : IsOpen O := isOpen_Ioi.preimage hr
  have hF : Continuous F := cf31ARRTWPairDirection_productContinuous31 p
  have hs : Continuous (fun z : Y => Real.sqrt (radius (a z))) :=
    Real.continuous_sqrt.comp hr
  have hz (z : Y) (h : z ∈ O) : Real.sqrt (radius (a z)) ≠ 0 :=
    (Real.sqrt_pos.mpr h).ne'
  have hH : ContinuousOn H O :=
    (ha.fst.continuousOn.div hs.continuousOn hz).prodMk
      (ha.snd.continuousOn.div hs.continuousOn hz)
  have e : Set.EqOn F H (O ∩ S) := by
    intro z hz
    obtain ⟨U,hU⟩ := hz.2
    subst z
    have hpa : 0 < radius (a (cf31ARRTWOpenEllipsoid31 U)) := hz.1
    obtain ⟨hr₁,hr₂⟩ := cf31ARRTWOrderedParentGap_open31 U p B hi hj
    exact (cf31ARRTWOpenPairDirection31 U p).trans
      ((congrArg cf31UnitPhase hr₂).trans (cf31UnitPhase_pos_smul _ hr₁ _ hpa))
  have cover : O ∩ closure S ⊆ closure (O ∩ S) := by
    intro z hz
    exact hO.inter_closure hz
  have e' : Set.EqOn F H (O ∩ closure S) :=
    e.of_subset_closure hF.continuousOn (hH.mono Set.inter_subset_left)
      (fun _ hz => ⟨hz.1,subset_closure hz.2⟩) cover
  exact e' (show w ∈ O ∩ closure S from ⟨hpos,hw⟩)

/-- Both original ordered coordinate slots are equal, not just the
product of the two directions in a harmonic edge. -/
theorem cf31ARRTWOrderedParentPairFactor_onClosure31 (p : CFDoubleOpenPair31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (hi : p.val.1 ∈ B.val) (hj : p.val.2 ∈ B.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (hpos : 0 < radius (cf31ARRTWOrderedParentGap31 p B hi hj w)) (r : Bool) :
    cf31ARRTWPairPointOfDirection31 r (cf31UnitPhase (cf31ARRTWOrderedParentGap31 p B hi hj w)) =
      cf31ARRTWA8PairFactor31 p r w :=
  (congrArg (cf31ARRTWPairPointOfDirection31 r)
      (cf31ARRTWOrderedParentDirection_onClosure31 p B hi hj w hw hpos).symm).trans
    (cf31ARRTWPairPointOfDirection_read31 p (w (cf31ARRTWPairSubset31 p)) r)

#print axioms cf31ARRTWOrderedParentDirection_onClosure31
#print axioms cf31ARRTWOrderedParentPairFactor_onClosure31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
