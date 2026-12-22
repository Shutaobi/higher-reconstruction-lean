import HigherReconstruction.HHAngularGraphGround

/-! The positive-affine action in CF A.8 and its algebraic inverse in
the actual first-point-i gauge. No topology or integral is presumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K]
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 130000

def cfAffinePoint31 (a s : K) (x : K × K) : K × K := (a+s*x.1,s*x.2)

def cfAffinePointNormalize31 (a s : K) (x : K × K) : K × K := ((x.1-a)/s,x.2/s)

theorem cfAffine_restore_normalized31 (a s : K) (hs : s ≠ 0) (x : K × K) :
    cfAffinePoint31 a s (cfAffinePointNormalize31 a s x) = x := by
  apply Prod.ext
  · change a + s*((x.1-a)/s) = x.1
    rw [mul_comm s,div_mul_cancel₀ _ hs]
    ring
  · change s*(x.2/s) = x.2
    rw [mul_comm s,div_mul_cancel₀ _ hs]

theorem cfAffine_normalize_restored31 (a s : K) (hs : s ≠ 0) (x : K × K) :
    cfAffinePointNormalize31 a s (cfAffinePoint31 a s x) = x := by
  apply Prod.ext
  · change (a+s*x.1-a)/s = x.1
    rw [show a+s*x.1-a = s*x.1 by ring]
    exact ((eq_div_iff hs).mpr (by ring)).symm
  · change (s*x.2)/s = x.2
    exact ((eq_div_iff hs).mpr (by ring)).symm

theorem cfAffinePoint_injective31 (a s : K) (hs : s ≠ 0) :
    Function.Injective (cfAffinePoint31 a s) :=
  Function.LeftInverse.injective
    (show Function.LeftInverse (cfAffinePointNormalize31 a s) (cfAffinePoint31 a s) from
      cfAffine_normalize_restored31 a s hs)

theorem cfAffineNormalize_injective31 (a s : K) (hs : s ≠ 0) :
    Function.Injective (cfAffinePointNormalize31 a s) :=
  Function.LeftInverse.injective
    (show Function.LeftInverse (cfAffinePoint31 a s) (cfAffinePointNormalize31 a s) from
      cfAffine_restore_normalized31 a s hs)

#print axioms cfAffine_restore_normalized31
#print axioms cfAffine_normalize_restored31
#print axioms cfAffinePoint_injective31
#print axioms cfAffineNormalize_injective31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
