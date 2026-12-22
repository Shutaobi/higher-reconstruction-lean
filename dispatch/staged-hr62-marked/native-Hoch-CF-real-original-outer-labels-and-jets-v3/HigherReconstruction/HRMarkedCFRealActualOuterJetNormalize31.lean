import HigherReconstruction.HRMarkedCFRealActualNearOriginalPairs31
import HigherReconstruction.HRMarkedCFRealActualOuterJetInverseLabels31
import HigherReconstruction.HRMarkedCFRealAffinePairNormalize31

/-! Read the actual entire original outer factor's point and tangent
on the same parent. At the single original collapsed mark use the
actual mark; all other coordinates are read from the surviving
original label. This read intertwines the same affine normalization. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} {b m : ℕ} {G : Codim b m} (F : RealFace G)
set_option maxHeartbeats 1450000

def cfRealNearOuterDecodePair31 (q : CFRealPointDirection31 K)
    (P : Vertex b m → CFRealPointDirection31 K) (w : CFRealOuterVertex31 F) : CFRealPointDirection31 K :=
  match cfRealNearOuterOriginalVertex31 F w with
  | none => q
  | some v => P v

theorem cfRealNearOuterDecodePair_map31 (q : CFRealPointDirection31 K)
    (P : Vertex b m → CFRealPointDirection31 K) (f : CFRealPointDirection31 K → CFRealPointDirection31 K)
    (w : CFRealOuterVertex31 F) :
    cfRealNearOuterDecodePair31 F (f q) (fun v => f (P v)) w =
      f (cfRealNearOuterDecodePair31 F q P w) := by
  cases e : cfRealNearOuterOriginalVertex31 F w <;> simp only [cfRealNearOuterDecodePair31,e]

variable [Field K] [LinearOrder K]
variable (h : F.Clean) (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))

theorem cfRealNearOuterDecodePair_actual31 (s ds : K)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis)
    (w : CFRealOuterVertex31 F) :
    let O := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
    cfRealNearOuterDecodePair31 F (O (cfRealOuterMark31 F (cfActualRealFaceLabels31 F)))
      (fun v => cfRealNearDirectionPair31 F h x y s ds j l v) w = O w := by
  let O := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
  change cfRealNearOuterDecodePair31 F (O (cfRealOuterMark31 F (cfActualRealFaceLabels31 F)))
    (fun v => cfRealNearDirectionPair31 F h x y s ds j l v) w = O w
  cases e : cfRealNearOuterOriginalVertex31 F w with
  | none =>
    simp only [cfRealNearOuterDecodePair31,e]
    exact congrArg O (cfRealNearOuterOriginalVertex_none31 F w e).symm
  | some v =>
    have ht := cfRealNearOuterOriginalVertex_some31 F w v e
    simp only [cfRealNearOuterDecodePair31,e,cfRealNearDirectionPair31,cfRealInsertPair31,ht,Sum.elim_inr]
    rfl

theorem cfRealNearOuterDecodePair_actualNormalize31 (s ds a t da dt : K)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis)
    (w : CFRealOuterVertex31 F) :
    let O := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
    let N := cfRealAffineNormalizePair31 a t da dt
    cfRealNearOuterDecodePair31 F (N (O (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))))
      (fun v => N (cfRealNearDirectionPair31 F h x y s ds j l v)) w = N (O w) :=
  (cfRealNearOuterDecodePair_map31 F _ _ _ w).trans
    (congrArg (cfRealAffineNormalizePair31 a t da dt) (cfRealNearOuterDecodePair_actual31 F h x y s ds j l w))

#print axioms cfRealNearOuterDecodePair_map31
#print axioms cfRealNearOuterDecodePair_actual31
#print axioms cfRealNearOuterDecodePair_actualNormalize31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
