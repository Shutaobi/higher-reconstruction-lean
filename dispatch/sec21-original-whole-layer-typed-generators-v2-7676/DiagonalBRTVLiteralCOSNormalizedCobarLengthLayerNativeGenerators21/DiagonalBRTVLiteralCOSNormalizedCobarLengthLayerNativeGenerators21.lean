import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerNativeContractionWord21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerCoeffRealizeReadMk21

/-! Surjective generation of the actual positive-length quotient, with
the exact original word read on its basis and zero off length.
No homotopy or differential operation appears in these declarations. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

private def exactWordProjection21 (n : ℕ) :
    Words k (CleanBlock21 u) →ₗ[k] normalizedCobExactCoefficients21 k u n := by
  letI : DecidablePred (· ∈ normalizedCobExactCoeffIndices21 u n) :=
    fun w => Nat.decEq (normalizedCobCleanLetterLength21 u w) (n+1)
  exact Finsupp.restrictDom k k (normalizedCobExactCoeffIndices21 u n)

private theorem exactWordProjection_coeff21 (n : ℕ) (x : Words k (CleanBlock21 u))
    (w : FreeMonoid (CleanBlock21 u)) :
    (exactWordProjection21 u n x).val w =
      if normalizedCobCleanLetterLength21 u w = n+1 then x w else 0 := rfl

private theorem exactWordProjection_single21 (n : ℕ) (w : FreeMonoid (CleanBlock21 u)) :
    (exactWordProjection21 u n (MonoidAlgebra.single w (1:k))).val =
      if normalizedCobCleanLetterLength21 u w = n+1 then MonoidAlgebra.single w (1:k) else 0 := by
  apply Finsupp.ext
  intro v
  rw [exactWordProjection_coeff21]
  by_cases hv : v = w
  · subst v
    by_cases hw : normalizedCobCleanLetterLength21 u w = n+1 <;> simp [hw]
  · have hz : (MonoidAlgebra.single w (1:k) : Words k (CleanBlock21 u)) v = 0 := by
      by_contra h
      exact hv (Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr h)))
    by_cases hw : normalizedCobCleanLetterLength21 u w = n+1 <;> simp [hw,hz]

def originalLayerWordGen21 (n : ℕ) :
    Words k (CleanBlock21 u) →ₗ[k] normalizedCobLengthLayer21 k u n :=
  (normalizedCobLengthLayerMk21 k u n).comp
    ((normalizedCobLengthExactCoeffRealizeNative21 u n).comp (exactWordProjection21 u n))

theorem originalLayerWordGen_surj21 (n : ℕ) :
    Function.Surjective (originalLayerWordGen21 (k:=k) u n) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro y
  let E := normalizedCobCleanWordCoordinates21 k u
  let q := normalizedCobLengthLayerMk21 k u n
  let R := normalizedCobLengthExactCoeffRealizeNative21 (k:=k) u n
  refine ⟨E y.val,?_⟩
  change q (R (exactWordProjection21 u n (E y.val))) = q y
  have hread : exactWordProjection21 u n (E y.val) =
      normalizedCobLengthCoefficientRead21 (k:=k) u n y := by
    apply Subtype.ext
    apply Finsupp.ext
    intro w
    exact (exactWordProjection_coeff21 u n (E y.val) w).trans
      (normalizedCobLengthCoefficientRead_coeff21 u n y w).symm
  rw [hread]
  exact normalizedCobLengthLayerRealizeNative_readMk21 u n y

theorem originalLayerWordGen_single_exact21 (n : ℕ) (w : FreeMonoid (CleanBlock21 u))
    (hw : normalizedCobCleanLetterLength21 u w = n+1) :
    originalLayerWordGen21 (k:=k) u n (MonoidAlgebra.single w (1:k)) =
      normalizedCobLengthLayerMk21 k u n
        (normalizedCobLengthCleanWordRepNative21 (k:=k) u n (FreeMonoid.toList w) hw) := by
  let E := normalizedCobCleanWordCoordinates21 k u
  let q := normalizedCobLengthLayerMk21 k u n
  let R := normalizedCobLengthExactCoeffRealizeNative21 (k:=k) u n
  let y := normalizedCobLengthCleanWordRepNative21 (k:=k) u n (FreeMonoid.toList w) hw
  change q (R (exactWordProjection21 u n (MonoidAlgebra.single w (1:k)))) = q y
  apply congrArg q
  apply Subtype.ext
  change E.symm (exactWordProjection21 u n (MonoidAlgebra.single w (1:k))).val =
    normalizedCobCleanWord21 k u (FreeMonoid.toList w)
  rw [exactWordProjection_single21,if_pos hw,normalizedCobCoordinates_single_fromOriginal21,one_smul]

theorem originalLayerWordGen_single_off21 (n : ℕ) (w : FreeMonoid (CleanBlock21 u))
    (hw : normalizedCobCleanLetterLength21 u w ≠ n+1) :
    originalLayerWordGen21 (k:=k) u n (MonoidAlgebra.single w (1:k)) = 0 := by
  have hz : exactWordProjection21 u n (MonoidAlgebra.single w (1:k)) = 0 := by
    apply Subtype.ext
    exact (exactWordProjection_single21 (k:=k) u n w).trans (if_neg hw)
  change normalizedCobLengthLayerMk21 k u n (normalizedCobLengthExactCoeffRealizeNative21 u n
      (exactWordProjection21 u n (MonoidAlgebra.single w (1:k)))) = 0
  rw [hz,map_zero,map_zero]

#print axioms originalLayerWordGen21
#print axioms originalLayerWordGen_surj21
#print axioms originalLayerWordGen_single_exact21
#print axioms originalLayerWordGen_single_off21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
