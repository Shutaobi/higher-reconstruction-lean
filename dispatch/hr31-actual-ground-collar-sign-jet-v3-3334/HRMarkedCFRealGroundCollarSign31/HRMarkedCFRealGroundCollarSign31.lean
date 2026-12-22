import HigherReconstruction.HRMarkedCFRealGroundCollarCoordinates31
import HigherReconstruction.BarDesuspension

/-! Exact ground-only outward-normal exponent in the original fixed
aerial gauge: the s coordinate replaces the second consecutive
ground and is moved past all slots before that actual label. The
aerial slots contribute 2b, and outward versus inward reverses sign.
This is the rank/parity calculation, not a global corners theorem. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open HigherReconstruction.BarCoderivation
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} {G : Codim b m}
variable (F : RealFace G) (h : F.Clean)

theorem cfRealGroundCollarOutwardSign31 (ha : F.aerials.card=0) :
    -koszulSign K (2*(b:ℤ)+(cfRealGroundCollarLabel31 F h ha 1).val) =
      koszulSign K F.exponent := by
  rw [HigherReconstruction.BarDesuspension.neg_sign]
  have hr := cfRealGroundCollarLabel_rank31 F h ha (1 : Fin 2)
  change (cfRealGroundCollarLabel31 F h ha 1).val = F.before+1 at hr
  have e : 2*(b:ℤ)+(cfRealGroundCollarLabel31 F h ha 1).val+1 =
      F.exponent+2*((b:ℤ)-F.before) := by
    rw [hr,RealFace.exponent,(cfRealFaceInnerGround_actual31 F h ha).1]
    push_cast
    ring
  rw [e,HigherReconstruction.BarDesuspension.sign_even]

#print axioms cfRealGroundCollarOutwardSign31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
