import HigherReconstruction.DiagonalAngularFaceInterior
import HigherReconstruction.HRMarkedCFAffinePropagator31

/-! The true planar positive-affine action G₃, with complex
translation and positive real scale. Quotient C_r does not divide
out rotation. The algebraic inverse and pullback of the standard
angle differential are proved on the identical planar positions. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Classical
universe z
variable {K : Type z} [Field K]
set_option maxHeartbeats 1480000

def cfOriginalPlaneAffine31 (a : K × K) (s : K) (p : K × K) : K × K :=
  (a.1+s*p.1,a.2+s*p.2)

def cfOriginalPlaneNormalize31 (a : K × K) (s : K) (p : K × K) : K × K :=
  ((p.1-a.1)/s,(p.2-a.2)/s)

theorem cfOriginalPlaneAffine_zero31 (a : K × K) (s : K) : cfOriginalPlaneAffine31 a s 0 = a := by
  simp [cfOriginalPlaneAffine31,Prod.ext_iff]

theorem cfOriginalPlaneAffine_id31 (p : K × K) : cfOriginalPlaneAffine31 0 1 p = p := by
  simp [cfOriginalPlaneAffine31,Prod.ext_iff]

theorem cfOriginalPlaneAffine_comp31 (a b : K × K) (s t : K) (p : K × K) :
    cfOriginalPlaneAffine31 b t (cfOriginalPlaneAffine31 a s p) =
      cfOriginalPlaneAffine31 (cfOriginalPlaneAffine31 b t a) (t*s) p := by
  apply Prod.ext <;> simp only [cfOriginalPlaneAffine31] <;> ring

theorem cfOriginalPlaneAffine_restore31 (a : K × K) (s : K) (hs : s≠0) (p : K × K) :
    cfOriginalPlaneAffine31 a s (cfOriginalPlaneNormalize31 a s p) = p := by
  apply Prod.ext
  · change a.1+s*((p.1-a.1)/s) = p.1
    rw [mul_comm s,div_mul_cancel₀ _ hs]
    ring
  · change a.2+s*((p.2-a.2)/s) = p.2
    rw [mul_comm s,div_mul_cancel₀ _ hs]
    ring

theorem cfOriginalPlaneAffine_normalize31 (a : K × K) (s : K) (hs : s≠0) (p : K × K) :
    cfOriginalPlaneNormalize31 a s (cfOriginalPlaneAffine31 a s p) = p := by
  apply Prod.ext
  · change (a.1+s*p.1-a.1)/s = p.1
    exact (div_eq_iff hs).mpr (by ring)
  · change (a.2+s*p.2-a.2)/s = p.2
    exact (div_eq_iff hs).mpr (by ring)

theorem cfOriginalPlaneNormalize_asAffine31 (a : K × K) (s : K) (p : K × K) :
    cfOriginalPlaneNormalize31 a s p = cfOriginalPlaneAffine31 (-a.1/s,-a.2/s) s⁻¹ p := by
  apply Prod.ext <;> simp only [cfOriginalPlaneNormalize31,cfOriginalPlaneAffine31,div_eq_mul_inv] <;> ring

theorem cfOriginalPlaneAffine_radiusDiff31 (a : K × K) (s : K) (p q : K × K) :
    radius (cfOriginalPlaneAffine31 a s q-cfOriginalPlaneAffine31 a s p) = s^2 * radius (q-p) := by
  simp only [cfOriginalPlaneAffine31,Prod.fst_sub,Prod.snd_sub,radius]
  ring

def cfOriginalPlaneAffineVelocity31 (da : K × K) (ds s : K) (p v : K × K) : K × K :=
  (da.1+ds*p.1+s*v.1,da.2+ds*p.2+s*v.2)

theorem cfOriginalPlaneAngularAffine_pull31 (a da : K × K) (s ds : K) (hs : s≠0)
    (p q v w : K × K) :
    dArg (cfOriginalPlaneAffine31 a s q-cfOriginalPlaneAffine31 a s p)
      (cfOriginalPlaneAffineVelocity31 da ds s q w-cfOriginalPlaneAffineVelocity31 da ds s p v) =
      dArg (q-p) (w-v) := by
  have hp : cfOriginalPlaneAffine31 a s q-cfOriginalPlaneAffine31 a s p =
      (s*(q-p).1,s*(q-p).2) := by
    apply Prod.ext <;> simp only [cfOriginalPlaneAffine31,Prod.fst_sub,Prod.snd_sub] <;> ring
  have hv : cfOriginalPlaneAffineVelocity31 da ds s q w - cfOriginalPlaneAffineVelocity31 da ds s p v =
      (ds*(q-p).1+s*(w-v).1,ds*(q-p).2+s*(w-v).2) := by
    apply Prod.ext <;> simp only [cfOriginalPlaneAffineVelocity31,Prod.fst_sub,Prod.snd_sub] <;> ring
  rw [hp,hv]
  exact cfDArg_radialScale31 s ds hs (q-p) (w-v)

#print axioms cfOriginalPlaneAffine_comp31
#print axioms cfOriginalPlaneAffine_restore31
#print axioms cfOriginalPlaneAffine_normalize31
#print axioms cfOriginalPlaneNormalize_asAffine31
#print axioms cfOriginalPlaneAffine_radiusDiff31
#print axioms cfOriginalPlaneAngularAffine_pull31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
