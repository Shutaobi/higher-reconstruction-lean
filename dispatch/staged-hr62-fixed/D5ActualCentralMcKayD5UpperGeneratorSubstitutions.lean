import D5ActualCentralMcKayD5OriginalUpperRead

/-! The two literal binary-dihedral substitutions on the same upper
formal series ring as the actual original central map. These are
continuous substitutions of the two variables, not abstract actions
on a replacement invariant-ring presentation. Their fixed-ring
identification is a later step. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X HasSubst substAlgHom)
universe u
variable (K : Type u) [Field K]

private def originalD5UpperRotationVars (z w : K) : Bool → D5McKayUpperRing K
  | false => C z * X false
  | true => C w * X true

private theorem originalD5UpperRotation_hasSubst (z w : K) :
    HasSubst (originalD5UpperRotationVars K z w) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro j
  cases j <;> simp [originalD5UpperRotationVars]

/-- Pullback of the two rotation coordinates in their original order. -/
def originalD5UpperRotation (z w : K) : D5McKayUpperRing K →ₐ[K] D5McKayUpperRing K :=
  substAlgHom (originalD5UpperRotation_hasSubst K z w)

theorem originalD5UpperRotation_first (z w : K) :
    originalD5UpperRotation K z w (X false) = C z * X false :=
  MvPowerSeries.substAlgHom_X (originalD5UpperRotation_hasSubst K z w) false

theorem originalD5UpperRotation_second (z w : K) :
    originalD5UpperRotation K z w (X true) = C w * X true :=
  MvPowerSeries.substAlgHom_X (originalD5UpperRotation_hasSubst K z w) true

private def originalD5UpperReflectionVars : Bool → D5McKayUpperRing K
  | false => -X true
  | true => X false

private theorem originalD5UpperReflection_hasSubst :
    HasSubst (originalD5UpperReflectionVars K) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro j
  cases j <;> simp [originalD5UpperReflectionVars]

/-- Pullback of the signed reflection (-v,u), not the unsigned swap. -/
def originalD5UpperReflection : D5McKayUpperRing K →ₐ[K] D5McKayUpperRing K :=
  substAlgHom (originalD5UpperReflection_hasSubst K)

theorem originalD5UpperReflection_first :
    originalD5UpperReflection K (X false) = -X true :=
  MvPowerSeries.substAlgHom_X (originalD5UpperReflection_hasSubst K) false

theorem originalD5UpperReflection_second :
    originalD5UpperReflection K (X true) = X false :=
  MvPowerSeries.substAlgHom_X (originalD5UpperReflection_hasSubst K) true

#print axioms originalD5UpperRotation_first
#print axioms originalD5UpperRotation_second
#print axioms originalD5UpperReflection_first
#print axioms originalD5UpperReflection_second
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
