import HigherReconstruction.HRMarkedCFRealActualParentRawTangent31

/-! The actual positive-scale Type-(a) near chart evaluates exactly the
original propagator in the first-i gauge. The chart proof and the
affine row bridge use the same actual parent label and never an
assumed equality with an independent volume or selected graph. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

theorem cfRealActualNearParentPrintedProp31 (s ds : K) (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (hs : 0<s)
    (gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) s) (e : Arc b m) :
    let U := cfRealActualNearConfig31 F h x y s hs gaps
    let v := cfRealNearParentRawTangent31 F h x y s ds j l
    let p := cfRealNearDirectionPair31 F h x y s ds j l (.inl e.1)
    let q := cfRealNearDirectionPair31 F h x y s ds j l e.2
    form (cfNormalizeAffineRaw31 U) (cfNormalizeRawVelocity31 U v) e.1 e.2 =
      cfRealAmbientProp31 p.1 q.1 p.2 q.2 := by
  let U := cfRealActualNearConfig31 F h x y s hs gaps
  let v := cfRealNearParentRawTangent31 F h x y s ds j l
  let p := cfRealNearDirectionPair31 F h x y s ds j l (.inl e.1)
  let q := cfRealNearDirectionPair31 F h x y s ds j l e.2
  change form (cfNormalizeAffineRaw31 U) (cfNormalizeRawVelocity31 U v) e.1 e.2 =
    cfRealAmbientProp31 p.1 q.1 p.2 q.2
  have hp : U.air e.1 = p.1 := cfRealNearParentRawPoint_reads31 F h x y s ds j l hs gaps (.inl e.1)
  have hq : cfOriginalRawPoint31 U e.2 = q.1 := cfRealNearParentRawPoint_reads31 F h x y s ds j l hs gaps e.2
  have hdp : v.air e.1 = p.2 := cfRealNearParentRawTangent_reads31 F h x y s ds j l (.inl e.1)
  have hdq : cfOriginalRawTangent31 v e.2 = q.2 := cfRealNearParentRawTangent_reads31 F h x y s ds j l e.2
  simpa only [hp,hq,hdp,hdq,cfRealAmbientProp31] using (cfOriginalRawAngularForm_readsGauge31 U v e.1 e.2).symm

#print axioms cfRealActualNearParentPrintedProp31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
