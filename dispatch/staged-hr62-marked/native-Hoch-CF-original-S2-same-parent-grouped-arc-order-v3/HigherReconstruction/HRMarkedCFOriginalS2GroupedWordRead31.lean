import HigherReconstruction.HRMarkedCFOriginalS2GroupedArcs31
import HigherReconstruction.HRMarkedCFOriginalS2RefilledSiteOrder31

/-! The inside/reattached outside words, evaluated on the actual
refilled graph, are one and the same original typed tau word in its
factor-induced order. This does not identify that order with the
original arbitrary printed edge order without a permutation sign. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1400000

theorem cfOriginalS2GroupedWord_actual31 {I : Type}
    (u : CFOriginalS2RefillSelection31 F L h) (c : ↥G.arcs → Option I) :
    let cc := (cfOriginalS2ColourSplit31 F L h I) c
    cfOriginalS2RefilledColouredOrder31 F L h (cfOriginalS2GroupedOrd31 F L h) u c =
      cfOriginalS2InnerParentColouredWord31 F L h cc.1 ++
      cfOriginalS2OuterParentColouredWord31 F L h u cc.2 := by
  dsimp only
  let E := cfRealActualAxes31 F L h
  let f : ↥G.arcs → CFActualColouredArc31 b m I :=
    fun a => (((cfOriginalS2RefilledArcs31 F L h u) a).val,c a)
  change List.ofFn (f ∘ cfOriginalS2GroupedOrd31 F L h) = _
  rw [← List.map_ofFn,cfOriginalS2GroupedArcs_ofFn31,cfOriginalS2GroupedArcs31,
    List.map_append,List.map_map,List.map_map,cfOriginalS2InnerParentColouredWord31,
    cfOriginalS2OuterParentColouredWord31]
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro i _
    change ((((cfOriginalS2RefilledAxisEquiv31 F L h u) (E.symm (E (.inl i)))).val),c (E (.inl i))) =
      ((E (.inl i)).val,c (E (.inl i)))
    rw [E.symm_apply_apply,cfOriginalS2RefilledAxis_val31,cfOriginalS2RefillAllArc31]
  · apply List.map_congr_left
    intro i _
    change ((((cfOriginalS2RefilledAxisEquiv31 F L h u) (E.symm (E (.inr i)))).val),c (E (.inr i))) =
      (cfOriginalS2RefillOutsideArc31 F L h i (u i),c (E (.inr i)))
    rw [E.symm_apply_apply,cfOriginalS2RefilledAxis_val31,cfOriginalS2RefillAllArc31]

#print axioms cfOriginalS2GroupedWord_actual31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
