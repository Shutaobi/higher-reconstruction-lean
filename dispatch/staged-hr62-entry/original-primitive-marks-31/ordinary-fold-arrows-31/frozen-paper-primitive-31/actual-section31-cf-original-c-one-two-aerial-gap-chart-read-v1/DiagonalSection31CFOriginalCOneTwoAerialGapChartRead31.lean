import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoAerialGapRange31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairTripleRead31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoThreeFactorProjection31
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

/-! The same original retained factors on each noncollapsed aerial-only
gap. No child is replaced by a tuple of independent limiting ratios.
The continuously reconstructed triples, together with the literal
whole parent, prove the inverse topology on the existing compact
chamber. No smooth atlas or global Stokes is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31COneTwoGroundPairTriple_parentRawRead31
  from HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairTripleRead31

theorem cf31COneTwoAerialGap_tripleRadius_pos31 (i : Fin 3)
    (w : cf31COneTwoAerialGapSource31 i) (j : Fin 2) :
    0 < cf31ARRTWClusterRadius31 Finset.univ
      (cf31COneTwoGroundPairTriplePoints31 j (cf31COneTwoGroundPairParentRead31 w.val)) := by
  let C := w.val
  let B := cf31ARRTWWholeRetained31 0 2
  let T := cf31COneTwoTriple31 j
  let x := cf31COneTwoTripleUpper31 j
  let g := cf31COneTwoTripleGround31 j
  let s : ℝ := 2*(j.val:ℝ)-1
  let X := cf31COneTwoParentX31 C.val
  let H := cf31COneTwoParentH31 C.val
  let D := cf31COneTwoParentD31 C.val
  let r := cf31ARRTWActualChildScale31 B T (Finset.subset_univ _) C.val
  have ex := cf31COneTwoGroundPairTriple_parentRawRead31 j C x
  have eg := cf31COneTwoGroundPairTriple_parentRawRead31 j C g
  change cf31COneTwoParentAt31 C.val cf31COneTwoUpper31 = (X/2,H) at ex
  change cf31COneTwoParentAt31 C.val (cf31COneTwoGround31 j) = (-X/2+s*D/2,0) at eg
  have hX : (cf31COneTwoParentAt31 C.val cf31COneTwoUpper31 -
      cf31COneTwoParentAt31 C.val (cf31COneTwoGround31 j)).1 = X-s*D/2 := by
    rw [ex,eg]
    change X/2-(-X/2+s*D/2) = X-s*D/2
    ring
  have hr : 0 < r := by
    have hnon : 0 ≤ r := Real.sqrt_nonneg _
    apply lt_of_le_of_ne hnon
    intro hzero
    have h := cf31ARRTWActualChildGap_onClosure31 B T (Finset.subset_univ _) x g C.val C.property
    change cf31COneTwoParentAt31 C.val cf31COneTwoUpper31 -
      cf31COneTwoParentAt31 C.val (cf31COneTwoGround31 j) = r • _ at h
    rw [← hzero,zero_smul] at h
    have e : (cf31COneTwoParentAt31 C.val cf31COneTwoUpper31 -
        cf31COneTwoParentAt31 C.val (cf31COneTwoGround31 j)).1 = 0 := congrArg Prod.fst h
    exact cf31COneTwoAerialGap_nativeGroundGaps31 i w j (hX.symm.trans e)
  have ec : cf31ARRTWActualChildInParent31 B T (Finset.subset_univ _) C.val =
      cf31COneTwoGroundPairTriplePoints31 j (cf31COneTwoGroundPairParentRead31 C) :=
    funext (cf31COneTwoGroundPairTriple_parentRawRead31 j C)
  change 0 < cf31ARRTWClusterRadius31 Finset.univ
      (cf31COneTwoGroundPairTriplePoints31 j (cf31COneTwoGroundPairParentRead31 C))
  rw [← ec]
  exact hr

theorem cf31COneTwoAerialGap_tripleNativeRead31 (i : Fin 3)
    (w : cf31COneTwoAerialGapSource31 i) (j : Fin 2) (a : ↥(cf31COneTwoTriple31 j).val) :
    (w.val.val (cf31COneTwoTriple31 j)).val a =
      cf31ARRTWClusterShape31 Finset.univ
        (cf31COneTwoGroundPairTriplePoints31 j (cf31COneTwoGroundPairParentRead31 w.val)) a := by
  let C := w.val
  let B := cf31ARRTWWholeRetained31 0 2
  let T := cf31COneTwoTriple31 j
  have hc : cf31ARRTWActualChildInParent31 B T (Finset.subset_univ _) C.val =
      cf31COneTwoGroundPairTriplePoints31 j (cf31COneTwoGroundPairParentRead31 C) :=
    funext (cf31COneTwoGroundPairTriple_parentRawRead31 j C)
  have hr : 0 < cf31ARRTWActualChildScale31 B T (Finset.subset_univ _) C.val := by
    change 0 < cf31ARRTWClusterRadius31 Finset.univ
      (cf31ARRTWActualChildInParent31 B T (Finset.subset_univ _) C.val)
    rw [hc]
    exact cf31COneTwoAerialGap_tripleRadius_pos31 i w j
  have h := cf31ARRTWRetainedChild_onClosure31 B T (Finset.subset_univ _) a C.val C.property hr
  rw [hc] at h
  exact h.symm

private theorem cf31COneTwoAerialGap_parent_eqOfRead31 (i : Fin 3)
    (w : cf31COneTwoAerialGapSource31 i) :
    cf31COneTwoAerialGapParent31 (cf31COneTwoAerialGapRead31 w.val) =
      cf31COneTwoGroundPairParentRead31 w.val := by
  have h := (cf31COneTwoParent_spherical31 w.val.val w.val.property).2.2
  exact cf31COneTwoAerialGapParent_fromParent31 (cf31COneTwoGroundPairParentRead31 w.val) w.property.1 h

theorem cf31COneTwoAerialGapScalar_injective31 (i : Fin 3)
    (w z : cf31COneTwoAerialGapSource31 i)
    (e : cf31COneTwoGroundPairParentRead31 w.val = cf31COneTwoGroundPairParentRead31 z.val) :
    w = z := by
  have hX := congrArg (fun p : CF31COneTwoGroundPairParentScalar31 => p.1) e
  have hH := congrArg (fun p : CF31COneTwoGroundPairParentScalar31 => p.2.1) e
  have hD := congrArg (fun p : CF31COneTwoGroundPairParentScalar31 => p.2.2) e
  have he := cf31COneTwoParent_factorEqOfScalar31 w.val.val z.val.val w.val.property z.val.property hX hH hD
  have ht (j : Fin 2) : w.val.val (cf31COneTwoTriple31 j) = z.val.val (cf31COneTwoTriple31 j) := by
    apply Subtype.ext
    funext a
    rw [cf31COneTwoAerialGap_tripleNativeRead31 i w j a,
      cf31COneTwoAerialGap_tripleNativeRead31 i z j a,e]
  apply Subtype.ext
  apply Subtype.ext
  exact cf31COneTwoThreeFactor_injOn31 w.val.property z.val.property (Prod.ext he (funext ht))

def cf31COneTwoAerialGapChartRead31 (i : Fin 3) (w : cf31COneTwoAerialGapSource31 i) :
    cf31COneTwoAerialGapTarget31 i :=
  ⟨cf31COneTwoAerialGapRead31 w.val,⟨w.property.2,
    div_nonneg (cf31COneTwoParent_spherical31 w.val.val w.val.property).1 w.property.1.le⟩⟩

private theorem cf31COneTwoAerialGapChartRead_bijective31 (i : Fin 3) :
    Function.Bijective (cf31COneTwoAerialGapChartRead31 i) := by
  constructor
  · intro w z ew
    have e : cf31COneTwoAerialGapRead31 w.val = cf31COneTwoAerialGapRead31 z.val := congrArg Subtype.val ew
    apply cf31COneTwoAerialGapScalar_injective31 i w z
    exact (cf31COneTwoAerialGap_parent_eqOfRead31 i w).symm.trans
      ((congrArg cf31COneTwoAerialGapParent31 e).trans (cf31COneTwoAerialGap_parent_eqOfRead31 i z))
  · intro p
    obtain ⟨w,e,_⟩ := cf31COneTwoAerialGap_fill31 i p.val p.property
    exact ⟨w,Subtype.ext e⟩

theorem cf31COneTwoAerialGapChartRead_continuous31 (i : Fin 3) :
    Continuous (cf31COneTwoAerialGapChartRead31 i) := by
  let C := cf31COneTwoAerialGapSource31 i
  have h : Continuous (fun w : C => cf31COneTwoGroundPairParentRead31 w.val) :=
    cf31COneTwoGroundPairParentRead_continuous31.comp continuous_subtype_val
  have hn (w : C) : cf31COneTwoParentD31 w.val.val ≠ 0 := (show 0 < cf31COneTwoParentD31 w.val.val from w.property.1).ne'
  have h' : Continuous (fun w : C => cf31COneTwoAerialGapRead31 w.val) :=
    ((h.fst.div h.snd.snd hn).add continuous_const).prodMk (h.snd.fst.div h.snd.snd hn)
  exact h'.subtype_mk _

def cf31COneTwoAerialGapChartEquiv31 (i : Fin 3) :
    (cf31COneTwoAerialGapSource31 i) ≃ (cf31COneTwoAerialGapTarget31 i) :=
  Equiv.ofBijective (cf31COneTwoAerialGapChartRead31 i) (cf31COneTwoAerialGapChartRead_bijective31 i)

theorem cf31COneTwoAerialGapChartEquiv_nativeRead31 (i : Fin 3)
    (p : cf31COneTwoAerialGapTarget31 i) :
    cf31COneTwoGroundPairParentRead31 ((cf31COneTwoAerialGapChartEquiv31 i).symm p).val =
      cf31COneTwoAerialGapParent31 p.val := by
  let f := cf31COneTwoAerialGapChartEquiv31 i
  let w := f.symm p
  have h : cf31COneTwoAerialGapRead31 w.val = p.val :=
    congrArg Subtype.val (f.apply_symm_apply p)
  exact (cf31COneTwoAerialGap_parent_eqOfRead31 i w).symm.trans
    (congrArg cf31COneTwoAerialGapParent31 h)

#print axioms cf31COneTwoAerialGap_tripleRadius_pos31
#print axioms cf31COneTwoAerialGap_tripleNativeRead31
#print axioms cf31COneTwoAerialGapChartRead_continuous31
#print axioms cf31COneTwoAerialGapChartEquiv31
#print axioms cf31COneTwoAerialGapChartEquiv_nativeRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
