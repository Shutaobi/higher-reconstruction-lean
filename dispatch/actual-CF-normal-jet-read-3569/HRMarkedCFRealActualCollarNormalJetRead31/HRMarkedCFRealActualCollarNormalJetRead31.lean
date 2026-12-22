import HigherReconstruction.HRMarkedCFRealActualCollarNormalRead31
import HigherReconstruction.HRMarkedCFRealGroundCollarJet31

/-! The actual normal derivative is read by the same labels and the
same center-scale decoder as the actual point. The exceptional
two-ground factor has no inner tangent axis, so the original
consecutive ground velocities determine the normal there too. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1550000

theorem cfRealFactorAxis_emptyIfNoAerial31 {a n : ℕ} (B : Factor a n) (ha : a=0) : IsEmpty B.Axis := by
  cases B with
  | ground => exact ⟨fun i => Fin.elim0 i⟩
  | graph _ => omega

theorem cfRealNearCenterScaleJet_read31 (s ds : K)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis) :
    let q := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
      (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))
    cfRealNearCenterScale31 F h (fun v => (cfRealNearDirectionPair31 F h x y s ds j l v).2) =
      (q.2.1,ds) := by
  let q := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
    (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))
  change cfRealNearCenterScale31 F h (fun v => (cfRealNearDirectionPair31 F h x y s ds j l v).2) =
    (q.2.1,ds)
  by_cases ha : 0<F.aerials.card
  · rw [cfRealNearCenterScale31,dif_pos ha]
    exact congrArg (fun z : CFRealPointDirection31 K => z.2)
      (cfRealNearAerialAnchor_pair31 F h x y ha s ds j l)
  · have ha₀ : F.aerials.card=0 := by omega
    have hj : j = none := by
      cases j with
      | none => rfl
      | some i => exact ((cfRealFactorAxis_emptyIfNoAerial31 (cfRealNearInner31 F h) ha₀).false i).elim
    rw [hj,cfRealNearCenterScale31,dif_neg ha]
    let w (i : Fin 2) := (cfRealNearDirectionPair31 F h x y s ds none l
      (.inr (cfRealGroundCollarLabel31 F h ha₀ i))).2.1
    have ew (i : Fin 2) : w i = cfRealGroundCollarJet31 q.2.1 ds i :=
      cfRealGroundCollarVelocity31 F h x y ha₀ s ds l i
    change (w 0,w 1-w 0) = (q.2.1,ds)
    rw [ew 0,ew 1]
    have z : ((0:Fin 2).val : K) = 0 := by norm_num
    have o : ((1:Fin 2).val : K) = 1 := by norm_num
    simp only [cfRealGroundCollarJet31,z,o,mul_zero,add_zero,mul_one,add_sub_cancel_left]

#print axioms cfRealFactorAxis_emptyIfNoAerial31
#print axioms cfRealNearCenterScaleJet_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
