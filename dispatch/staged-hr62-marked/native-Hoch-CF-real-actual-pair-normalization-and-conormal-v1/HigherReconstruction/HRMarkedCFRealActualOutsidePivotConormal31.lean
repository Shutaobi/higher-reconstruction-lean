import HigherReconstruction.HRMarkedCFRealActualDecodedOriginalInnerJet31

/-! At the actual zero real-face normal, normalizing at any original
surviving aerial point changes the true original ds by division by
that same aerial's height. The point derivative of the change in
scale does not contribute to the conormal at zero. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1450000

theorem cfRealNearActualZeroFace_outsidePivotRead31 (ds : K)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis)
    (i : Fin (b+1)) (hi : i ∉ F.aerials) :
    let Q := fun v => cfRealNearDirectionPair31 F h x y 0 ds j l v
    let p := Q (.inl i)
    (cfRealNearCenterScalePair31 F h (fun v =>
      cfRealAffineNormalizePair31 p.1.1 p.1.2 p.2.1 p.2.2 (Q v))).2.2 = ds/p.1.2 := by
  let Q := fun v => cfRealNearDirectionPair31 F h x y 0 ds j l v
  let p := Q (.inl i)
  change (cfRealNearCenterScalePair31 F h (fun v =>
    cfRealAffineNormalizePair31 p.1.1 p.1.2 p.2.1 p.2.2 (Q v))).2.2 = ds/p.1.2
  have hp : 0 < p.1.2 := by
    change 0 < (cfRealNearDirectionPair31 F h x y 0 ds j l (.inl i)).1.2
    rw [cfRealNearDirectionPair_point31,cfRealNearParentAir_outer31 F h x y 0 i hi]
    exact cfRealActualFactorAirPositive31 (cfRealNearOuter31 F h) y
      ((cfActualRealFaceLabels31 F).oa.symm ⟨i,hi⟩)
  rw [cfRealNearCenterScalePair_normalize31 F h _ _ _ _ (ne_of_gt hp)]
  let q := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
    (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))
  have ec : cfRealNearCenterScalePair31 F h Q = ((cfRealNearCenter31 F h y,0),(q.2.1,ds)) :=
    cfRealNearCenterScalePair_original31 F h x y 0 ds j l
  rw [ec]
  change (ds-p.2.2*((0:K)/p.1.2))/p.1.2 = ds/p.1.2
  rw [zero_div,mul_zero,sub_zero]

#print axioms cfRealNearActualZeroFace_outsidePivotRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
