import HROriginalKMD5GenericLocalQuotientRead

/-! The original local quotient respects the true coefficient field
K((t)). This is checked on the original K[[t]] and extended using
the actual fraction-ring uniqueness, not by identifying the residue
field alone. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular HROriginalKMTargetSingularAxis
open scoped nonZeroDivisors
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

theorem actualD5GenericLocalQuotientRead_comp_coeff :
    (actualD5GenericLocalQuotientRead c).comp (originalD5AmbientGenericCoeff c) =
      originalD5TargetGenericCoeff c := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Base K))
  apply RingHom.ext
  intro t
  change actualD5GenericLocalQuotientRead c
    (originalD5AmbientGenericCoeff c (algebraMap (Base K) (Generic K) t)) =
      originalD5TargetGenericCoeff c (algebraMap (Base K) (Generic K) t)
  rw [originalD5AmbientGenericCoeff_read, originalD5TargetGenericCoeff_read,
    actualD5GenericLocalQuotientRead_on_original]
  rfl

theorem actualD5GenericLocalQuotientRead_coeff (z : Generic K) :
    actualD5GenericLocalQuotientRead c (originalD5AmbientGenericCoeff c z) =
      originalD5TargetGenericCoeff c z :=
  RingHom.congr_fun (actualD5GenericLocalQuotientRead_comp_coeff c) z

#print axioms actualD5GenericLocalQuotientRead_comp_coeff
#print axioms actualD5GenericLocalQuotientRead_coeff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
