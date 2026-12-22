import HigherReconstruction.HRMarkedCFRealActualCollarOuterRead31

/-! Exact inverse labels for the actual selected outer factor. The
one missing original vertex is precisely its marked new ground
point. This retains both the original ground-side order and the
actual outside-aerial label, with no new numbering. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
set_option maxHeartbeats 1450000

def cfRealNearOuterOriginalVertex31 : CFRealOuterVertex31 F → Option (Vertex b m)
  | .inl i => some (.inl (((cfActualRealFaceLabels31 F).oa i).val))
  | .inr i => ((cfActualRealFaceLabels31 F).og i).map (fun p => .inr p.val)

theorem cfRealNearOuterOriginalVertex_some31 (w : CFRealOuterVertex31 F) (v : Vertex b m)
    (e : cfRealNearOuterOriginalVertex31 F w = some v) :
    cfRealInsertionTag31 F (cfActualRealFaceLabels31 F) v = .inr w := by
  cases w with
  | inl i =>
    let p := (cfActualRealFaceLabels31 F).oa i
    have ev : (Sum.inl p.val : Vertex b m) = v := Option.some.inj e
    subst v
    have hi : ¬ inside F.aerials F.grounds (.inl p.val) := p.property
    simp only [cfRealInsertionTag31,cfDecodeOutsideTarget31,dif_neg hi]
    change Sum.inr (Sum.inl ((cfActualRealFaceLabels31 F).oa.symm
      ((cfActualRealFaceLabels31 F).oa i))) = Sum.inr (Sum.inl i)
    rw [Equiv.symm_apply_apply]
  | inr i =>
    cases h : (cfActualRealFaceLabels31 F).og i with
    | none => simp [cfRealNearOuterOriginalVertex31,h] at e
    | some p =>
      have ev : (Sum.inr p.val : Vertex b m) = v :=
        Option.some.inj (by simpa only [cfRealNearOuterOriginalVertex31,h,Option.map_some] using e)
      subst v
      have hi : ¬ inside F.aerials F.grounds (.inr p.val) := p.property
      simp only [cfRealInsertionTag31,cfDecodeOutsideTarget31,dif_neg hi]
      change Sum.inr (Sum.inr ((cfActualRealFaceLabels31 F).og.symm (some p))) = Sum.inr (Sum.inr i)
      rw [← h,Equiv.symm_apply_apply]

theorem cfRealNearOuterOriginalVertex_none31 (w : CFRealOuterVertex31 F)
    (e : cfRealNearOuterOriginalVertex31 F w = none) :
    w = cfRealOuterMark31 F (cfActualRealFaceLabels31 F) := by
  cases w with
  | inl i => simp [cfRealNearOuterOriginalVertex31] at e
  | inr i =>
    have h : (cfActualRealFaceLabels31 F).og i = none := by
      cases hx : (cfActualRealFaceLabels31 F).og i with
      | none => rfl
      | some p => simp [cfRealNearOuterOriginalVertex31,hx] at e
    change Sum.inr i = Sum.inr ((cfActualRealFaceLabels31 F).og.symm none)
    rw [← h,Equiv.symm_apply_apply]

#print axioms cfRealNearOuterOriginalVertex_some31
#print axioms cfRealNearOuterOriginalVertex_none31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
