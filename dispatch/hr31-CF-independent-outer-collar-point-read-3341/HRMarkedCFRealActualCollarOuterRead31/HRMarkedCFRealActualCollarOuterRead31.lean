import HigherReconstruction.HRMarkedCFRealActualNearParentPoints31

/-! Recover all coordinates of the actual original outer factor.
The new real point uses the recovered center. Each other coordinate
uses its exact original label, not a chosen new outer cover. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} {b m : ℕ} {G : Codim b m} (F : RealFace G)
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 145000

def cfRealNearOuterReadPoint31 [Zero K] (t : K) (P : Vertex b m → K × K) :
    CFRealOuterVertex31 F → K × K
  | .inl i => P (.inl (((cfActualRealFaceLabels31 F).oa i).val))
  | .inr i => match cfRealFaceOuterGroundEquiv31 F i with
    | none => (t,0)
    | some j => ((P (.inr j.val)).1,0)

variable [Field K] [LinearOrder K]
variable (h : F.Clean) (x : (cfRealNearInner31 F h).X (K:=K))
  (y : (cfRealNearOuter31 F h).X (K:=K))

theorem cfRealNearOuterOriginalPoints31 (s : K) :
    cfRealNearOuterReadPoint31 F (cfRealNearCenter31 F h y) (cfRealNearParentPoint31 F h x y s) =
      cfRealFactorPoint31 (cfRealNearOuter31 F h) y := by
  funext v
  cases v with
  | inl i =>
    let p := (cfActualRealFaceLabels31 F).oa i
    change cfRealNearParentPoint31 F h x y s (.inl p.val) =
      cfRealFactorPoint31 (cfRealNearOuter31 F h) y (.inl i)
    have e := cfRealNearParentAir_outer31 F h x y s p.val p.property
    exact e.trans (congrArg (fun j => cfRealFactorPoint31 (cfRealNearOuter31 F h) y (.inl j))
      ((cfActualRealFaceLabels31 F).oa.symm_apply_apply i))
  | inr i =>
    cases hc : cfRealFaceOuterGroundEquiv31 F i with
    | none =>
      have e : cfRealExactGroundMark31 F = i := (cfRealFaceOuterGroundEquiv31 F).injective
        (((cfRealFaceOuterGroundEquiv31 F).apply_symm_apply none).trans hc.symm)
      simp only [cfRealNearOuterReadPoint31,hc]
      apply Prod.ext
      · exact congrArg (fun j => (cfRealFactorPoint31 (cfRealNearOuter31 F h) y (.inr j)).1) e
      · exact (cfRealFactorPoint_ground31 (cfRealNearOuter31 F h) y i).symm
    | some j =>
      have e : cfRealExactGroundOutside31 F j = i := (cfRealFaceOuterGroundEquiv31 F).injective
        (((cfRealFaceOuterGroundEquiv31 F).apply_symm_apply (some j)).trans hc.symm)
      simp only [cfRealNearOuterReadPoint31,hc]
      apply Prod.ext
      · exact (cfRealNearParentGround_outer31 F h x y s j.val j.property).trans
          (congrArg (fun l => (cfRealFactorPoint31 (cfRealNearOuter31 F h) y (.inr l)).1) e)
      · exact (cfRealFactorPoint_ground31 (cfRealNearOuter31 F h) y i).symm

#print axioms cfRealNearOuterOriginalPoints31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
