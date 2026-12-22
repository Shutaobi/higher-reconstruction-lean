import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleCollarRightInverse31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureCompact31
import Mathlib.Topology.Neighborhoods

/-! Scalar read and compact image of the same original all-subset carrier.
This retains exactly the whole-factor three coordinates, both coordinates
of the chosen original triple, and its actual scale. Compactness proves
closedness of this image, not an independent choice of a lifted corner. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

abbrev CF31COneTwoCollarScalar31 := ℝ × ℝ × ℝ × (ℝ × ℝ) × ℝ

def cf31COneTwoNativeCollarRead31 (j : Fin 2) (w : cf31ARRTWOpenEllipsoidClosure31 0 2) :
    CF31COneTwoCollarScalar31 :=
  (cf31COneTwoParentX31 w.val,cf31COneTwoParentH31 w.val,cf31COneTwoParentD31 w.val,
    cf31COneTwoTripleDirection31 j w.val,cf31COneTwoActualTripleScale31 j w.val)

theorem cf31COneTwoNativeCollarRead_continuous31 (j : Fin 2) :
    Continuous (cf31COneTwoNativeCollarRead31 j) := by
  let C := cf31ARRTWOpenEllipsoidClosure31 0 2
  let p (i : CFDoubleLabels31 0 2) (w : C) := cf31COneTwoParentAt31 w.val i
  have hp (i : CFDoubleLabels31 0 2) : Continuous (p i) :=
    (cf31COneTwoParentAt_continuous31 i).comp continuous_subtype_val
  have hX : Continuous (fun w : C => cf31COneTwoParentX31 w.val) :=
    (hp cf31COneTwoUpper31).fst.sub
      (((hp (cf31COneTwoGround31 0)).fst.add (hp (cf31COneTwoGround31 1)).fst).div_const 2)
  have hH : Continuous (fun w : C => cf31COneTwoParentH31 w.val) :=
    (hp cf31COneTwoUpper31).snd
  have hD : Continuous (fun w : C => cf31COneTwoParentD31 w.val) :=
    (hp (cf31COneTwoGround31 1)).fst.sub (hp (cf31COneTwoGround31 0)).fst
  let T := cf31COneTwoTriple31 j
  have hT : Continuous (fun w : C => w.val T) :=
    (show Continuous (fun z : CF31ARRTWEllipsoidProduct31 0 2 => z T) from continuous_apply T).comp
      continuous_subtype_val
  have hval : Continuous (fun z : CF31ARRTWEllipsoid (↥T.val) => z.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  have hread (i : ↥T.val) : Continuous (fun w : C => (w.val T).val i) :=
    (show Continuous (fun z : ↥T.val → ℝ × ℝ => z i) from continuous_apply i).comp (hval.comp hT)
  have hU : Continuous (fun w : C => cf31COneTwoTripleDirection31 j w.val) :=
    ((hread (cf31COneTwoTripleUpper31 j)).fst.sub (hread (cf31COneTwoTripleGround31 j)).fst).prodMk
      (hread (cf31COneTwoTripleUpper31 j)).snd
  have hR : Continuous (fun w : C => cf31COneTwoActualTripleScale31 j w.val) :=
    (cf31ARRTWActualChildScale_continuous31 (cf31ARRTWWholeRetained31 0 2) T
      (Finset.subset_univ _)).comp continuous_subtype_val
  exact hX.prodMk (hH.prodMk (hD.prodMk (hU.prodMk hR)))

theorem cf31COneTwoNativeCollarRead_closedRange31 (j : Fin 2) :
    IsClosed (Set.range (cf31COneTwoNativeCollarRead31 j)) := by
  letI : CompactSpace (cf31ARRTWOpenEllipsoidClosure31 0 2) :=
    cf31ARRTWOpenEllipsoidClosure_compactSpace31 0 2
  exact (isCompact_range (cf31COneTwoNativeCollarRead_continuous31 j)).isClosed

def cf31COneTwoCollarValue31 (j : Fin 2) (p : ℝ × (ℝ × ℝ)) : CF31COneTwoCollarScalar31 :=
  let r := p.1
  let u := p.2.1
  let v := p.2.2
  (cf31COneTwoCollarX31 j r u v,r*v,cf31COneTwoCollarD31 j r u v,(u,v),r)

theorem cf31COneTwoCollarRadicand_continuous31 :
    Continuous (fun p : ℝ × (ℝ × ℝ) => cf31COneTwoCollarRadicand31 p.1 p.2.1 p.2.2) := by
  let C := ℝ × (ℝ × ℝ)
  have hr : Continuous (fun p : C => p.1) := continuous_fst
  have hu : Continuous (fun p : C => p.2.1) := continuous_snd.fst
  have hv : Continuous (fun p : C => p.2.2) := continuous_snd.snd
  change Continuous (fun p : C => 3-2*(p.1*p.2.1)^2-6*(p.1*p.2.2)^2)
  exact (continuous_const.sub (continuous_const.mul ((hr.mul hu).pow 2))).sub
    (continuous_const.mul ((hr.mul hv).pow 2))

theorem cf31COneTwoCollarValue_continuous31 (j : Fin 2) :
    Continuous (cf31COneTwoCollarValue31 j) := by
  let C := ℝ × (ℝ × ℝ)
  let s := cf31COneTwoGroundSide31 j
  have hr : Continuous (fun p : C => p.1) := continuous_fst
  have hu : Continuous (fun p : C => p.2.1) := continuous_snd.fst
  have hv : Continuous (fun p : C => p.2.2) := continuous_snd.snd
  have hδ := hr.mul hu
  have hH := hr.mul hv
  have hQ : Continuous (fun p : C => cf31COneTwoCollarRadicand31 p.1 p.2.1 p.2.2) :=
    cf31COneTwoCollarRadicand_continuous31
  have hD : Continuous (fun p : C => cf31COneTwoCollarD31 j p.1 p.2.1 p.2.2) := by
    change Continuous (fun p : C => (2/3:ℝ)*
      (-s*(p.1*p.2.1)+Real.sqrt (cf31COneTwoCollarRadicand31 p.1 p.2.1 p.2.2)))
    exact continuous_const.mul
      ((continuous_const.mul hδ).add (Real.continuous_sqrt.comp hQ))
  have hX : Continuous (fun p : C => cf31COneTwoCollarX31 j p.1 p.2.1 p.2.2) :=
    hδ.add ((continuous_const.mul hD).div_const 2)
  exact hX.prodMk (hH.prodMk (hD.prodMk (continuous_snd.prodMk hr)))

#print axioms cf31COneTwoNativeCollarRead_continuous31
#print axioms cf31COneTwoNativeCollarRead_closedRange31
#print axioms cf31COneTwoCollarRadicand_continuous31
#print axioms cf31COneTwoCollarValue_continuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
