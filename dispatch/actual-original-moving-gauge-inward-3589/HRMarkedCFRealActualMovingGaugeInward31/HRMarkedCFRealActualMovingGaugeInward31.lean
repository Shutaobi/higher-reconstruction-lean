import HigherReconstruction.HRMarkedCFRealActualCollarNormalJetRead31
import HigherReconstruction.HRMarkedCFRealActualCollarNormalGaugeCovariance31

/-! Actual original Type-(a) collar, zero scale: after any moving
positive real-affine read of the same vertices, inwardness is
equivalent to positivity of the original ds, not merely a freely
chosen orientation sign. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1450000

theorem cfRealNearActualZeroFace_movingGaugeInward31 (ds db dt t : K) (ht : 0<t)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis) :
    let Q (v : Vertex b m) := cfRealNearDirectionPair31 F h x y 0 ds j l v
    0 < (cfRealNearCenterScale31 F h (fun v => cfAffineVelocity31 db dt t (Q v).1 (Q v).2)).2 ↔ 0<ds := by
  let Q (v : Vertex b m) := cfRealNearDirectionPair31 F h x y 0 ds j l v
  have e : (fun v => (Q v).1) = cfRealNearParentPoint31 F h x y 0 :=
    funext fun v => cfRealNearDirectionPair_point31 F h x y 0 ds j l v
  have h₀ : (cfRealNearCenterScale31 F h (fun v => (Q v).1)).2 = 0 := by
    rw [e,cfRealNearCenterScale_read31 F h x y 0]
  have hD : (cfRealNearCenterScale31 F h (fun v => (Q v).2)).2 = ds :=
    congrArg (fun z : K × K => z.2) (cfRealNearCenterScaleJet_read31 F h x y 0 ds j l)
  change 0 < (cfRealNearCenterScale31 F h
    (fun v => cfAffineVelocity31 db dt t (Q v).1 (Q v).2)).2 ↔ 0<ds
  rw [cfRealNearCenterScale_affineJet31 F h db dt t (fun v => (Q v).1) (fun v => (Q v).2)]
  change 0 < dt*(cfRealNearCenterScale31 F h (fun v => (Q v).1)).2+
    t*(cfRealNearCenterScale31 F h (fun v => (Q v).2)).2 ↔ 0<ds
  rw [h₀,hD,mul_zero,zero_add]
  constructor
  · intro hd
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hn)) hd
  · exact mul_pos ht

#print axioms cfRealNearActualZeroFace_movingGaugeInward31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
