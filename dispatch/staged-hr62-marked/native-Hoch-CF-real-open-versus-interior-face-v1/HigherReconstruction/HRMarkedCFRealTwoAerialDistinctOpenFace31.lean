import HigherReconstruction.HRMarkedCFRealOpenFaceInteriorSeparation31
import HigherReconstruction.DiagonalAngularFaceTwo

/-! Apply the original open-face distinction to the literal
TwoAerial chart used in the CF formula, including its fixed first
aerial, at the actual normal value zero. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m : ℕ} {G : Codim 1 m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1500000

theorem cfRealTwoAerialZero_interiorSignature31 (a c : K) (z : Fin m → K)
    (hz : StrictMono z) : CFInteriorOpenSignature31 (point (TwoAerial.chart 0 a c z)) := by
  constructor
  · intro i
    fin_cases i
    · exact zero_lt_one
    · change (0:K) < 1 + 0*c
      simpa only [zero_mul,add_zero] using (zero_lt_one : (0:K) < 1)
  · exact hz

theorem cfRealOpenFace_notTwoAerialZero31 (a c : K) (z : Fin m → K)
    (hz : StrictMono z) (t s : K)
    (e : ∀ v, point (TwoAerial.chart 0 a c z) v =
      cfAffinePoint31 t s (cfRealNearParentPoint31 F h x y 0 v)) : False :=
  cfRealOpenFace_notAffineInterior31 F h x y _ (cfRealTwoAerialZero_interiorSignature31 a c z hz) t s e

#print axioms cfRealTwoAerialZero_interiorSignature31
#print axioms cfRealOpenFace_notTwoAerialZero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
