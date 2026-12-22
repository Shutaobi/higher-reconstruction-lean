import HigherReconstruction.HRMarkedCFRealActualGapSimultaneous31
import HigherReconstruction.HRMarkedCFActualGroundRankRelative31
import HigherReconstruction.HRMarkedCFRealOriginalInsertionPairs31
import HigherReconstruction.HRMarkedCFRealComputedOriginalFaceRows31

/-! The actual real-face insertion at a positive normal scale, before
choosing the parent affine gauge. These are the original label maps
and the identical shifted/scaled edge chart used in the row proof. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 145000

abbrev cfRealNearInner31 := cfRealInnerActualGraph31 F (cfActualRealFaceLabels31 F) h
abbrev cfRealNearOuter31 := cfRealOuterActualGraph31 F (cfActualRealFaceLabels31 F) h

def cfRealNearCenter31 (y : (cfRealNearOuter31 F h).X (K:=K)) : K :=
  (cfRealFactorPoint31 (cfRealNearOuter31 F h) y (.inr (cfRealExactGroundMark31 F))).1

def cfRealNearParentPoint31 (x : (cfRealNearInner31 F h).X (K:=K))
    (y : (cfRealNearOuter31 F h).X (K:=K)) (s : K) (v : Vertex b m) : K × K :=
  let P := cfRealFactorDirectionalPair31 (cfRealNearInner31 F h) x none
  let Q := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y none
  (cfRealInsertPair31 F (cfActualRealFaceLabels31 F) (cfRealNearCenter31 F h y) s 0 0 P Q v).1

theorem cfRealNearParentAir_inner31 (x : (cfRealNearInner31 F h).X (K:=K))
    (y : (cfRealNearOuter31 F h).X (K:=K)) (s : K) (i : Fin (b+1)) (hi : i ∈ F.aerials) :
    cfRealNearParentPoint31 F h x y s (.inl i) =
      cfAffinePoint31 (cfRealNearCenter31 F h y) s
        (cfRealFactorPoint31 (cfRealNearInner31 F h) x (.inl ((cfActualRealFaceLabels31 F).ia.symm ⟨i,hi⟩))) := by
  simp [cfRealNearParentPoint31,cfRealInsertPair31,cfRealInsertionTag31,inside,hi,
    cfInsideTarget31,cfRealApplyAffinePair31,cfRealFactorDirectionalPair31]

theorem cfRealNearParentAir_outer31 (x : (cfRealNearInner31 F h).X (K:=K))
    (y : (cfRealNearOuter31 F h).X (K:=K)) (s : K) (i : Fin (b+1)) (hi : i ∉ F.aerials) :
    cfRealNearParentPoint31 F h x y s (.inl i) =
      cfRealFactorPoint31 (cfRealNearOuter31 F h) y (.inl ((cfActualRealFaceLabels31 F).oa.symm ⟨i,hi⟩)) := by
  simp [cfRealNearParentPoint31,cfRealInsertPair31,cfRealInsertionTag31,inside,hi,
    cfDecodeOutsideTarget31,cfRealFactorDirectionalPair31]

theorem cfRealNearParentGround_inner31 (x : (cfRealNearInner31 F h).X (K:=K))
    (y : (cfRealNearOuter31 F h).X (K:=K)) (s : K) (i : Fin m) (hi : i ∈ F.grounds) :
    (cfRealNearParentPoint31 F h x y s (.inr i)).1 =
      cfRealNearCenter31 F h y +
        s*(cfRealFactorPoint31 (cfRealNearInner31 F h) x (.inr ((cfActualRealFaceLabels31 F).ig.symm ⟨i,hi⟩))).1 := by
  simp [cfRealNearParentPoint31,cfRealInsertPair31,cfRealInsertionTag31,inside,hi,
    cfInsideTarget31,cfRealApplyAffinePair31,cfRealFactorDirectionalPair31,cfAffinePoint31]

theorem cfRealNearParentGround_outer31 (x : (cfRealNearInner31 F h).X (K:=K))
    (y : (cfRealNearOuter31 F h).X (K:=K)) (s : K) (i : Fin m) (hi : i ∉ F.grounds) :
    (cfRealNearParentPoint31 F h x y s (.inr i)).1 =
      (cfRealFactorPoint31 (cfRealNearOuter31 F h) y (.inr (cfRealExactGroundOutside31 F ⟨i,hi⟩))).1 := by
  simp [cfRealNearParentPoint31,cfRealInsertPair31,cfRealInsertionTag31,inside,hi,
    cfDecodeOutsideTarget31,cfRealFactorDirectionalPair31,cfActualRealFaceLabels31,cfRealExactGroundOutside31]

#print axioms cfRealNearParentAir_inner31
#print axioms cfRealNearParentAir_outer31
#print axioms cfRealNearParentGround_inner31
#print axioms cfRealNearParentGround_outer31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
