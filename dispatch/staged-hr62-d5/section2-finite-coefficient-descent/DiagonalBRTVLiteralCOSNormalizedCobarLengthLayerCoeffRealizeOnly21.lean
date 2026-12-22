import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerCoefficientRead21

/-! Realize the exact next-length coefficients by the original inverse
clean-word coordinates, and read them back on the original filtered
carrier. No map with source the length quotient is needed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

def normalizedCobLengthExactCoeffRealizeNative21 (n : ℕ) :
    normalizedCobExactCoefficients21 k u n →ₗ[k] normalizedCobLengthAtMost21 k u (n+1) := by
  let E := normalizedCobCleanWordCoordinates21 k u
  let r : normalizedCobExactCoefficients21 k u n →ₗ[k] NormalizedBlockAlgebra21 k u :=
    E.symm.toLinearEquiv.toLinearMap.comp (normalizedCobExactCoefficients21 k u n).subtype
  refine r.codRestrict _ ?_
  intro y
  apply (mem_normalizedCobLengthAtMost21 u (n+1) (r y)).mpr
  intro w hw
  have hy : E (r y) = y.val := E.apply_symm_apply y.val
  have hw' : w ∈ (E (r y)).support := hw
  rw [hy] at hw'
  exact le_of_eq ((Finsupp.mem_supported k y.val).mp y.property hw')

theorem normalizedCobLengthExactCoeffRealizeNative_section21 (n : ℕ)
    (y : normalizedCobExactCoefficients21 k u n) :
    normalizedCobLengthCoefficientRead21 u n (normalizedCobLengthExactCoeffRealizeNative21 u n y) = y := by
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  have hy : normalizedCobCleanWordCoordinates21 k u (normalizedCobLengthExactCoeffRealizeNative21 u n y).val =
      y.val := (normalizedCobCleanWordCoordinates21 k u).apply_symm_apply y.val
  rw [normalizedCobLengthCoefficientRead_coeff21,hy]
  by_cases hw : normalizedCobCleanLetterLength21 u w = n+1
  · exact if_pos hw
  · exact (if_neg hw).trans (((Finsupp.mem_supported' k y.val).mp y.property w hw).symm)

#print axioms normalizedCobLengthExactCoeffRealizeNative21
#print axioms normalizedCobLengthExactCoeffRealizeNative_section21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
