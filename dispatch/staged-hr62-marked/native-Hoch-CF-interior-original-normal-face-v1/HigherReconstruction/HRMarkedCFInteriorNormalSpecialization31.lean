import HigherReconstruction.HRMarkedCFAffinePropagator31
import HigherReconstruction.HRMarkedCFOriginalNoPole31

/-! Algebraic normal specialization at an actual interior collision.
The direct row cancels the nonzero inner scale and its radial derivative.
The reflected row has a nonzero denominator on the face and vanishes
on tangent vectors to that face. These are different mechanisms. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Classical
universe z
variable {K : Type z} [Field K]
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000

def cfInteriorNormalVelocity31 (c p v : K × K) (s ds : K) : K × K :=
  c + ds • p + s • v

def cfInteriorNormalDirect31 (c dc p q dp dq : K × K) (s ds : K) : K :=
  dArg ((c+s • q) - (c+s • p))
    (cfInteriorNormalVelocity31 dc q dq s ds - cfInteriorNormalVelocity31 dc p dp s ds)

def cfInteriorNormalReflected31 (c dc p q dp dq : K × K) (s ds : K) : K :=
  dArg ((c+s • q) - bar (c+s • p))
    (cfInteriorNormalVelocity31 dc q dq s ds - bar (cfInteriorNormalVelocity31 dc p dp s ds))

theorem cfInteriorNormalDirect_exact31 (c dc p q dp dq : K × K) (s ds : K) (hs : s ≠ 0) :
    cfInteriorNormalDirect31 c dc p q dp dq s ds = dArg (q-p) (dq-dp) := by
  have hp : (c+s • q) - (c+s • p) = s • (q-p) := by
    rw [smul_sub]
    abel
  have hv : cfInteriorNormalVelocity31 dc q dq s ds - cfInteriorNormalVelocity31 dc p dp s ds =
      ds • (q-p) + s • (dq-dp) := by
    unfold cfInteriorNormalVelocity31
    simp only [smul_sub]
    abel
  rw [cfInteriorNormalDirect31,hp,hv,cfDArg_radialScale31 s ds hs]

theorem cfInteriorNormalReflected_face31 (c dc p q dp dq : K × K) :
    cfInteriorNormalReflected31 c dc p q dp dq 0 0 = 0 := by
  unfold cfInteriorNormalReflected31 cfInteriorNormalVelocity31
  simp only [zero_smul,add_zero]
  change ((c.1-c.1)*(dc.2-(-dc.2)) - (c.2-(-c.2))*(dc.1-dc.1)) / radius (c - bar c) = 0
  simp

theorem cfInteriorNormalReflected_face_noPole31 [LinearOrder K] [IsStrictOrderedRing K]
    (c : K × K) (hc : 0 < c.2) : radius (c - bar c) ≠ 0 := by
  apply ne_of_gt
  apply cfRadius_pos_of_ne31
  intro hz
  have h := congrArg Prod.snd hz
  change c.2 - (-c.2) = 0 at h
  linarith

#print axioms cfInteriorNormalDirect_exact31
#print axioms cfInteriorNormalReflected_face31
#print axioms cfInteriorNormalReflected_face_noPole31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
