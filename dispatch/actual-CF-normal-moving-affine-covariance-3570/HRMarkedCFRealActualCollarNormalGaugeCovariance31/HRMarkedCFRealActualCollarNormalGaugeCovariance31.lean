import HigherReconstruction.HRMarkedCFRealActualCollarNormalRead31

/-! Exact covariance of the same original real collar's decoded
center, normal and jet under a possibly moving real affine gauge.
A positive gauge preserves the inward normal at the actual zero
face; the tangential derivative of the gauge scale drops out there. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1450000

theorem cfRealNearCenterScale_affine31 (a s : K) (P : Vertex b m → K × K) :
    cfRealNearCenterScale31 F h (fun v => cfAffinePoint31 a s (P v)) =
      cfAffinePoint31 a s (cfRealNearCenterScale31 F h P) := by
  by_cases ha : 0<F.aerials.card
  · simp only [cfRealNearCenterScale31,dif_pos ha]
  · simp only [cfRealNearCenterScale31,dif_neg ha,cfAffinePoint31]
    apply Prod.ext
    · rfl
    · dsimp
      ring

theorem cfRealNearCenterScale_affineJet31 (da ds s : K) (P D : Vertex b m → K × K) :
    cfRealNearCenterScale31 F h (fun v => cfAffineVelocity31 da ds s (P v) (D v)) =
      cfAffineVelocity31 da ds s (cfRealNearCenterScale31 F h P) (cfRealNearCenterScale31 F h D) := by
  by_cases ha : 0<F.aerials.card
  · simp only [cfRealNearCenterScale31,dif_pos ha]
  · simp only [cfRealNearCenterScale31,dif_neg ha,cfAffineVelocity31]
    apply Prod.ext
    · rfl
    · dsimp
      ring

variable [LinearOrder K] [IsStrictOrderedRing K]
theorem cfRealNearCenterScale_affineJet_zeroFacePositive31
    (da ds s : K) (P D : Vertex b m → K × K) (hs : 0<s)
    (hp : (cfRealNearCenterScale31 F h P).2 = 0) (hd : 0<(cfRealNearCenterScale31 F h D).2) :
    0 < (cfRealNearCenterScale31 F h (fun v => cfAffineVelocity31 da ds s (P v) (D v))).2 := by
  rw [cfRealNearCenterScale_affineJet31 F h da ds s P D]
  change 0<ds*(cfRealNearCenterScale31 F h P).2+s*(cfRealNearCenterScale31 F h D).2
  rw [hp,mul_zero,zero_add]
  exact mul_pos hs hd

#print axioms cfRealNearCenterScale_affine31
#print axioms cfRealNearCenterScale_affineJet31
#print axioms cfRealNearCenterScale_affineJet_zeroFacePositive31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
