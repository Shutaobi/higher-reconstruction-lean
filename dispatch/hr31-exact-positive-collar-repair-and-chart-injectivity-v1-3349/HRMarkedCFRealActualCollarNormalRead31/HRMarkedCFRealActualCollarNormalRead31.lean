import HigherReconstruction.HRMarkedCFRealActualAerialCollarAnchor31
import HigherReconstruction.HRMarkedCFRealGroundCollarCoordinates31

/-! One internal inverse for the center and scale of the actual
original real collar. A first selected aerial gives its height
when there is one; otherwise the two original consecutive grounds
give the positive difference. No new model or chart witness. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1080000
set_option synthInstance.maxHeartbeats 145000

def cfRealNearCenterScale31 (P : Vertex b m → K × K) : K × K :=
  if ha : 0<F.aerials.card then P (.inl (cfRealNearInnerAerialAnchor31 F ha))
  else
    let ha0 : F.aerials.card=0 := by omega
    let a := (P (.inr (cfRealGroundCollarLabel31 F h ha0 0))).1
    let b := (P (.inr (cfRealGroundCollarLabel31 F h ha0 1))).1
    (a,b-a)

theorem cfRealNearCenterScale_read31 (x : (cfRealNearInner31 F h).X (K:=K))
    (y : (cfRealNearOuter31 F h).X (K:=K)) (s : K) :
    cfRealNearCenterScale31 F h (cfRealNearParentPoint31 F h x y s) =
      (cfRealNearCenter31 F h y,s) := by
  unfold cfRealNearCenterScale31
  split_ifs with ha
  · exact cfRealNearAerialAnchor_point31 F h x y ha s
  · have ha0 : F.aerials.card=0 := by omega
    apply Prod.ext
    · change (cfRealNearParentPoint31 F h x y s (.inr (cfRealGroundCollarLabel31 F h ha0 0))).1 =
        cfRealNearCenter31 F h y
      have e : (0 : Fin 2).val = 0 := by decide
      simpa only [e,Nat.cast_zero,mul_zero,add_zero] using cfRealGroundCollarPoint31 F h x y ha0 s 0
    · exact cfRealGroundCollarScale31 F h x y ha0 s

#print axioms cfRealNearCenterScale_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
