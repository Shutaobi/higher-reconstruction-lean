import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerFirstSeparatorCoefficients21

/-! The signed first separator map on the original quotient
F_(n+1)/F_n. Read its actual next-length coefficients, apply
the original clean-word operation, and return via the same
inverse clean coordinates and the same quotient projection. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
private def nativeLengthCoeffLift21 {R A B : Type} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (p : Submodule R A) (f : A →ₗ[R] B)
    (h : LinearMap.ker f = p) : (A ⧸ p) →ₗ[R] B :=
  p.liftQ f (le_of_eq h.symm)

variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

set_option maxHeartbeats 480000 in
def normalizedCobLengthLayerCoeffView21 (n : ℕ) :
    normalizedCobLengthLayer21 k u n →ₗ[k] normalizedCobExactCoefficients21 k u n := by
  let F : Type := normalizedCobLengthAtMost21 k u (n+1)
  let Y : Type := normalizedCobExactCoefficients21 k u n
  let p : Submodule k F := normalizedCobLengthBelowInSucc21 k u n
  let read : F →ₗ[k] Y := normalizedCobLengthCoefficientRead21 (k:=k) u n
  have hk : LinearMap.ker read = p := normalizedCobLengthCoefficientRead_ker21 (k:=k) u n
  exact nativeLengthCoeffLift21 (R:=k) (A:=F) (B:=Y) p read hk

theorem normalizedCobLengthLayerCoeffView_mk21 (n : ℕ) (x : normalizedCobLengthAtMost21 k u (n+1)) :
    normalizedCobLengthLayerCoeffView21 u n (normalizedCobLengthLayerMk21 k u n x) =
      normalizedCobLengthCoefficientRead21 u n x := rfl

def normalizedCobLengthExactCoeffRealize21 (n : ℕ) :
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

private theorem normalizedCobLengthExactCoeffRealize_read21 (n : ℕ)
    (y : normalizedCobExactCoefficients21 k u n) :
    normalizedCobLengthCoefficientRead21 u n (normalizedCobLengthExactCoeffRealize21 u n y) = y := by
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  have hy : normalizedCobCleanWordCoordinates21 k u (normalizedCobLengthExactCoeffRealize21 u n y).val =
      y.val := (normalizedCobCleanWordCoordinates21 k u).apply_symm_apply y.val
  rw [normalizedCobLengthCoefficientRead_coeff21,hy]
  by_cases hw : normalizedCobCleanLetterLength21 u w = n+1
  · exact if_pos hw
  · exact (if_neg hw).trans (((Finsupp.mem_supported' k y.val).mp y.property w hw).symm)

def normalizedCobLengthLayerFirstSeparator21 (n : ℕ) :
    normalizedCobLengthLayer21 k u n →ₗ[k] normalizedCobLengthLayer21 k u n :=
  (normalizedCobLengthLayerMk21 k u n).comp
    ((normalizedCobLengthExactCoeffRealize21 u n).comp
      ((normalizedCobFirstSeparatorExact21 u n).comp (normalizedCobLengthLayerCoeffView21 u n)))

theorem normalizedCobLengthLayerFirstSeparator_view21 (n : ℕ) (x : normalizedCobLengthLayer21 k u n) :
    normalizedCobLengthLayerCoeffView21 u n (normalizedCobLengthLayerFirstSeparator21 u n x) =
      normalizedCobFirstSeparatorExact21 u n (normalizedCobLengthLayerCoeffView21 u n x) :=
  normalizedCobLengthExactCoeffRealize_read21 u n
    (normalizedCobFirstSeparatorExact21 u n (normalizedCobLengthLayerCoeffView21 u n x))

#print axioms normalizedCobLengthLayerCoeffView_mk21
#print axioms normalizedCobLengthExactCoeffRealize_read21
#print axioms normalizedCobLengthLayerFirstSeparator_view21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
