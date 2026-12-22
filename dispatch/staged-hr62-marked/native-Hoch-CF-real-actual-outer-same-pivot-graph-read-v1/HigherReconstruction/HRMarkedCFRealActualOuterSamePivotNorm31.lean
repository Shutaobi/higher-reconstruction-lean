import HigherReconstruction.HRMarkedCFRealActualOuterJetNormalize31
import HigherReconstruction.HRMarkedCFActualFactorAerialPairNormalize31

/-! The actual true outer reanchor derived from the original labelled
parent, for any surviving aerial of the same actual outside factor.
Its normalized point/jet is literally that factor's reanchor.
The special graph-chart consumer supplies the identical printed map. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {b m : ℕ} {G : Codim b m}
variable (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1450000

theorem cfRealNearOuterParentSamePivotNorm31 (s ds : K)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis)
    (ha : 0<b+1-F.aerials.card) (i : Fin (b+1-F.aerials.card)) (w : CFRealOuterVertex31 F) :
    let P := fun v => cfRealNearDirectionPair31 F h x y s ds j l v
    let O := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
    let p := P (.inl (((cfActualRealFaceLabels31 F).oa i).val))
    let N := cfRealAffineNormalizePair31 p.1.1 p.1.2 p.2.1 p.2.2
    cfRealNearOuterDecodePair31 F (N (O (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))))
      (fun v => N (P v)) (cfRealFactorSwapVertex31 ha i w) =
      cfRealFactorAerialNormalizedAt31 (cfRealNearOuter31 F h) y l ha i w := by
  let P := fun v => cfRealNearDirectionPair31 F h x y s ds j l v
  let O := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
  let p := P (.inl (((cfActualRealFaceLabels31 F).oa i).val))
  have e : p = O (.inl i) := cfRealNearOuterDecodePair_actual31 F h x y s ds j l (.inl i)
  change cfRealNearOuterDecodePair31 F
    (cfRealAffineNormalizePair31 p.1.1 p.1.2 p.2.1 p.2.2 (O (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))))
      (fun v => cfRealAffineNormalizePair31 p.1.1 p.1.2 p.2.1 p.2.2 (P v))
      (cfRealFactorSwapVertex31 ha i w) = _
  rw [e]
  exact cfRealNearOuterDecodePair_actualNormalize31 F h x y s ds _ _ _ _ j l (cfRealFactorSwapVertex31 ha i w)

#print axioms cfRealNearOuterParentSamePivotNorm31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
