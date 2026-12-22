import HigherReconstruction.HRMarkedCFRealActualNearParentPoints31

/-! Distinct original aerials stay distinct at any common admissible
small scale: inside/outside separately by actual affineness and
injectivity, and mixed pairs by their true strict height gap. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

theorem cfRealNearParentAir_positive31 (s : K) (hs : 0<s) (i : Fin (b+1)) :
    0 < (cfRealNearParentPoint31 F h x y s (.inl i)).2 := by
  by_cases hi : i ∈ F.aerials
  · rw [cfRealNearParentAir_inner31 F h x y s i hi]
    exact mul_pos hs (cfRealActualFactorAirPositive31 (cfRealNearInner31 F h) x _)
  · rw [cfRealNearParentAir_outer31 F h x y s i hi]
    exact cfRealActualFactorAirPositive31 (cfRealNearOuter31 F h) y _

omit [IsStrictOrderedRing K] in
theorem cfRealNearParentAir_injective31 (s : K) (hs : 0<s)
    (gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) s) :
    Function.Injective (fun i : Fin (b+1) => cfRealNearParentPoint31 F h x y s (.inl i)) := by
  intro i j e
  change cfRealNearParentPoint31 F h x y s (.inl i) =
    cfRealNearParentPoint31 F h x y s (.inl j) at e
  by_cases hi : i ∈ F.aerials <;> by_cases hj : j ∈ F.aerials
  · rw [cfRealNearParentAir_inner31 F h x y s i hi,cfRealNearParentAir_inner31 F h x y s j hj] at e
    have he := cfRealActualFactorAirInjective31 (cfRealNearInner31 F h) x
      (cfAffinePoint_injective31 _ _ (ne_of_gt hs) e)
    exact congrArg (fun p : ↥F.aerials => p.val) ((cfActualRealFaceLabels31 F).ia.symm.injective he)
  · rw [cfRealNearParentAir_inner31 F h x y s i hi,cfRealNearParentAir_outer31 F h x y s j hj] at e
    exact ((ne_of_lt (gaps.1 ((cfActualRealFaceLabels31 F).ia.symm ⟨i,hi⟩)
      ((cfActualRealFaceLabels31 F).oa.symm ⟨j,hj⟩))) (congrArg Prod.snd e)).elim
  · rw [cfRealNearParentAir_outer31 F h x y s i hi,cfRealNearParentAir_inner31 F h x y s j hj] at e
    exact ((ne_of_lt (gaps.1 ((cfActualRealFaceLabels31 F).ia.symm ⟨j,hj⟩)
      ((cfActualRealFaceLabels31 F).oa.symm ⟨i,hi⟩))) (congrArg Prod.snd e.symm)).elim
  · rw [cfRealNearParentAir_outer31 F h x y s i hi,cfRealNearParentAir_outer31 F h x y s j hj] at e
    have he := cfRealActualFactorAirInjective31 (cfRealNearOuter31 F h) y e
    exact congrArg (fun p : {i : Fin (b+1) // i ∉ F.aerials} => p.val)
      ((cfActualRealFaceLabels31 F).oa.symm.injective he)

#print axioms cfRealNearParentAir_positive31
#print axioms cfRealNearParentAir_injective31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
