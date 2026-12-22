import HigherReconstruction.HRMarkedCFRealActualAerialCollarAnchor31

/-! Actual two-sided point programme on the inside of a real
collar: original labelled parent point followed by the same positive
affine inverse recovers every coordinate of the selected inner
factor. Valid whether or not there is a collapsing aerial. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

def cfRealNearInnerOriginalVertex31 : CFRealInnerVertex31 F → Vertex b m
  | .inl i => .inl (((cfActualRealFaceLabels31 F).ia i).val)
  | .inr i => .inr (((cfActualRealFaceLabels31 F).ig i).val)

theorem cfRealNearInnerOriginalTag31 (v : CFRealInnerVertex31 F) :
    cfRealInsertionTag31 F (cfActualRealFaceLabels31 F) (cfRealNearInnerOriginalVertex31 F v) = .inl v := by
  cases v with
  | inl i => exact cfRealActualInnerAerialTag31 F i
  | inr i =>
    have w : inside F.aerials F.grounds (.inr (((cfActualRealFaceLabels31 F).ig i).val)) :=
      ((cfActualRealFaceLabels31 F).ig i).property
    change cfRealInsertionTag31 F (cfActualRealFaceLabels31 F)
      (.inr (((cfActualRealFaceLabels31 F).ig i).val)) = .inl (.inr i)
    rw [cfRealInsertionTag31,dif_pos w]
    change Sum.inl (Sum.inr ((cfActualRealFaceLabels31 F).ig.symm
      ((cfActualRealFaceLabels31 F).ig i))) = Sum.inl (Sum.inr i)
    rw [Equiv.symm_apply_apply]

variable (h : F.Clean) (x : (cfRealNearInner31 F h).X (K:=K))
  (y : (cfRealNearOuter31 F h).X (K:=K))

theorem cfRealNearInnerOriginalPoint31 (s : K) (v : CFRealInnerVertex31 F) :
    cfRealNearParentPoint31 F h x y s (cfRealNearInnerOriginalVertex31 F v) =
      cfAffinePoint31 (cfRealNearCenter31 F h y) s
        (cfRealFactorPoint31 (cfRealNearInner31 F h) x v) := by
  unfold cfRealNearParentPoint31 cfRealInsertPair31
  rw [cfRealNearInnerOriginalTag31 F v]
  rfl

theorem cfRealNearInnerOriginalInverse31 (s : K) (hs : s ≠ 0) (v : CFRealInnerVertex31 F) :
    cfAffinePointNormalize31 (cfRealNearCenter31 F h y) s
      (cfRealNearParentPoint31 F h x y s (cfRealNearInnerOriginalVertex31 F v)) =
        cfRealFactorPoint31 (cfRealNearInner31 F h) x v := by
  rw [cfRealNearInnerOriginalPoint31,cfAffine_normalize_restored31 _ _ hs]

#print axioms cfRealNearInnerOriginalTag31
#print axioms cfRealNearInnerOriginalInverse31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
