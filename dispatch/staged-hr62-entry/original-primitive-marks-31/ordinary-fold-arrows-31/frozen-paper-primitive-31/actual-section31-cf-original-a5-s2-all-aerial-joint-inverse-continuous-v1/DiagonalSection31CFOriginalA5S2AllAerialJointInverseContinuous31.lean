import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInnerBlockCoordinateRead31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialFullNormalRecover31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31
import Mathlib.Topology.Order.OrderClosed

/-! Continuity of the actual two-factor inverse-coordinate formulas
on the original target product. The tangential denominator is the
first upper height in the true inner B factor; the normal
denominator is the horizontal gap from the same first upper label
to the retained outside ground in the full factor. No range,
local-chart or compact-face identification is used here. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (ha : 0 < F.aerials.card)

private theorem cf31A5OriginalEllipsoid_eval_continuous31
    (S : CF31ARRTWRetainedSubset31 b m) (i : ↥S.val) :
    Continuous (fun w : CF31ARRTWEllipsoidProduct31 b m => (w S).val i) := by
  have hv : Continuous (fun v : CF31ARRTWEllipsoid (↥S.val) => v.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  exact (continuous_apply i).comp (hv.comp (continuous_apply S))

abbrev cf31A5AllAerialInverseInnerHeight31 (w : CF31ARRTWEllipsoidProduct31 b m) : ℝ :=
  ((w (cf31A5AllAerialInnerBlock31 F)).val (cf31A5AllAerialInnerBlockFirst31 F ha)).2

abbrev cf31A5AllAerialInverseFullHeight31 (w : CF31ARRTWEllipsoidProduct31 b m) : ℝ :=
  ((w (cf31A5AllAerialFullRetained31 b m)).val (cf31A5AllAerialFullFirst31 b m)).2

abbrev cf31A5AllAerialInverseFullGap31 (j : Fin m) (w : CF31ARRTWEllipsoidProduct31 b m) : ℝ :=
  ((w (cf31A5AllAerialFullRetained31 b m)).val (cf31A5AllAerialFullOutside31 (b:=b) j)).1 -
    ((w (cf31A5AllAerialFullRetained31 b m)).val (cf31A5AllAerialFullFirst31 b m)).1

private theorem cf31A5AllAerialInverseInnerHeight_continuous31 :
    Continuous (cf31A5AllAerialInverseInnerHeight31 F ha) :=
  (cf31A5OriginalEllipsoid_eval_continuous31 (cf31A5AllAerialInnerBlock31 F)
    (cf31A5AllAerialInnerBlockFirst31 F ha)).snd

private theorem cf31A5AllAerialInverseFullHeight_continuous31 :
    Continuous (cf31A5AllAerialInverseFullHeight31 (b:=b) (m:=m)) :=
  (cf31A5OriginalEllipsoid_eval_continuous31 (cf31A5AllAerialFullRetained31 b m)
    (cf31A5AllAerialFullFirst31 b m)).snd

private theorem cf31A5AllAerialInverseFullGap_continuous31 (j : Fin m) :
    Continuous (cf31A5AllAerialInverseFullGap31 (b:=b) j) :=
  (cf31A5OriginalEllipsoid_eval_continuous31 (cf31A5AllAerialFullRetained31 b m)
    (cf31A5AllAerialFullOutside31 (b:=b) j)).fst.sub
    (cf31A5OriginalEllipsoid_eval_continuous31 (cf31A5AllAerialFullRetained31 b m)
      (cf31A5AllAerialFullFirst31 b m)).fst

def cf31A5AllAerialInverseDenominators31 (j : {j : Fin m // j ∉ F.grounds}) :
    Set (CF31ARRTWEllipsoidProduct31 b m) :=
  {w | cf31A5AllAerialInverseInnerHeight31 F ha w ≠ 0 ∧
    cf31A5AllAerialInverseFullGap31 (b:=b) j.val w ≠ 0}

theorem cf31A5AllAerialInverseDenominators_isOpen31 (j : {j : Fin m // j ∉ F.grounds}) :
    IsOpen (cf31A5AllAerialInverseDenominators31 F ha j) :=
  (isOpen_ne_fun (cf31A5AllAerialInverseInnerHeight_continuous31 F ha) continuous_const).inter
    (isOpen_ne_fun (cf31A5AllAerialInverseFullGap_continuous31 (b:=b) j.val) continuous_const)

def cf31A5AllAerialJointInverseCoordinates31 (j : {j : Fin m // j ∉ F.grounds})
    (w : CF31ARRTWEllipsoidProduct31 b m) : CF31A5PositiveAmbient31 F :=
  (cf31A5AllAerialInnerBlockRead31 F ha (w (cf31A5AllAerialInnerBlock31 F)).val,
    (-1:ℝ)^F.before *
      (cf31A5AllAerialInverseFullHeight31 (b:=b) (m:=m) w /
        cf31A5AllAerialInverseFullGap31 (b:=b) j.val w))

theorem cf31A5AllAerialJointInverseCoordinates_continuousOn31
    (j : {j : Fin m // j ∉ F.grounds}) :
    ContinuousOn (cf31A5AllAerialJointInverseCoordinates31 F ha j)
      (cf31A5AllAerialInverseDenominators31 F ha j) := by
  let O := cf31A5AllAerialInverseDenominators31 F ha j
  let B := cf31A5AllAerialInnerBlock31 F
  let L := cf31A5AllAerialInnerBlockFromLabel31 F ha
  let V (i : ↥B.val) (w : CF31ARRTWEllipsoidProduct31 b m) := (w B).val i
  let H := cf31A5AllAerialInverseInnerHeight31 F ha
  let D := cf31A5AllAerialInverseFullGap31 (b:=b) j.val
  have hV (i : ↥B.val) : Continuous (V i) := cf31A5OriginalEllipsoid_eval_continuous31 B i
  have hH : Continuous H := cf31A5AllAerialInverseInnerHeight_continuous31 F ha
  have hD : Continuous D := cf31A5AllAerialInverseFullGap_continuous31 (b:=b) j.val
  have hn (w : CF31ARRTWEllipsoidProduct31 b m) (hw : w ∈ O) : H w ≠ 0 := hw.1
  have hd (w : CF31ARRTWEllipsoidProduct31 b m) (hw : w ∈ O) : D w ≠ 0 := hw.2
  have hinner : ContinuousOn
      (fun w : CF31ARRTWEllipsoidProduct31 b m => cf31A5AllAerialInnerBlockRead31 F ha (w B).val) O := by
    apply continuousOn_pi.mpr
    intro t
    rcases t with ⟨i,c⟩ | i
    · cases c
      · change ContinuousOn (fun w => ((V (L (.inl i.succ)) w).1-(V (L (.inl 0)) w).1)/H w) O
        exact ((hV (L (.inl i.succ))).fst.sub (hV (L (.inl 0))).fst).continuousOn.div
          hH.continuousOn hn
      · change ContinuousOn (fun w => (V (L (.inl i.succ)) w).2/H w) O
        exact (hV (L (.inl i.succ))).snd.continuousOn.div hH.continuousOn hn
    · change ContinuousOn (fun w => ((V (L (.inr (.inr i))) w).1-(V (L (.inl 0)) w).1)/H w) O
      exact ((hV (L (.inr (.inr i)))).fst.sub (hV (L (.inl 0))).fst).continuousOn.div
        hH.continuousOn hn
  have hnormal : ContinuousOn (fun w : CF31ARRTWEllipsoidProduct31 b m =>
      (-1:ℝ)^F.before * (cf31A5AllAerialInverseFullHeight31 (b:=b) (m:=m) w / D w)) O :=
    continuousOn_const.mul ((cf31A5AllAerialInverseFullHeight_continuous31 (b:=b) (m:=m)).continuousOn.div
      hD.continuousOn hd)
  exact hinner.prodMk hnormal

#print axioms cf31A5AllAerialInverseDenominators_isOpen31
#print axioms cf31A5AllAerialJointInverseCoordinates_continuousOn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
