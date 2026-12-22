import HigherReconstruction.D5GeoNormal
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-! The standard finite-jet comparison for equicharacteristic
completed scalar extension.  If m is the maximal ideal of R and
J its extension to L⊗_F R, the nth quotient is L⊗_F(R/m^n).
For R Noetherian this is L⊗_F of the corresponding quotient of R̂
(Stacks [00M9], [00MA]). A formal hypersurface presentation of R̂,
with h having zero constant coefficient, identifies these with
L[x,u,z]/((x,u,z)^n, h_L truncated mod (x,u,z)^n). Here one first
changes coefficients in a finite truncated polynomial ring, not
in the inverse limit. Taking the inverse limit gives the indicated
complete hypersurface. The statement below is this named generic
standard input; no assertion about any original D5 local ring is
built into it. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open Chart
open scoped TensorProduct
universe u

section
variable (F L R : Type u) [Field F] [Field L] [CommRing R] [IsLocalRing R]
variable [Algebra F L] [Algebra F R]

def geometricLocalTensorIdeal : Ideal (L ⊗[F] R) :=
  Ideal.map (Algebra.TensorProduct.includeRight : R →ₐ[F] L ⊗[F] R).toRingHom
    (IsLocalRing.maximalIdeal R)

abbrev GeometricLocalCompletion :=
  AdicCompletion (geometricLocalTensorIdeal F L R) (L ⊗[F] R)

def geometricLocalCompletionAlgebra : Algebra L (GeometricLocalCompletion F L R) :=
  ((algebraMap (L ⊗[F] R) (GeometricLocalCompletion F L R)).comp
    (algebraMap L (L ⊗[F] R))).toAlgebra

end

def localCompletionCoefficientAlgebra (F R : Type u) [Field F] [CommRing R]
    [IsLocalRing R] [Algebra F R] :
    Algebra F (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
  ((algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)).comp (algebraMap F R)).toAlgebra

def NoetherianHypersurfaceGeometricCompletion_00M9_00MA : Prop :=
  ∀ (F L R : Type u) [Field F] [Field L] [CommRing R] [IsLocalRing R]
    [Algebra F L] [Algebra F R] (h : Ring3 F),
    IsNoetherianRing R →
    MvPowerSeries.constantCoeff h = 0 →
    (letI := localCompletionCoefficientAlgebra F R
     Nonempty (AdicCompletion (IsLocalRing.maximalIdeal R) R ≃ₐ[F] completeAt h)) →
    letI := geometricLocalCompletionAlgebra F L R
    Nonempty (GeometricLocalCompletion F L R ≃ₐ[L]
      completeAt (MvPowerSeries.map (algebraMap F L) h))

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
