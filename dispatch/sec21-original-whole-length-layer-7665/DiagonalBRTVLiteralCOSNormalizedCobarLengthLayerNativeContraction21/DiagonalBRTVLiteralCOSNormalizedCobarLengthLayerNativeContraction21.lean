import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerNativeContractionWord21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerCoeffRealizeReadMk21

/-! The contraction identity on every element of the actual positive
original length layer. Generate it by projecting the original finite
clean coordinates and using the original inverse and quotient map.
The representative argument uses the actual lower kernel, not a
coefficient-view map out of the quotient. -/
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

private def originalLayerWordGen21 (n : ℕ) :
    Words k (CleanBlock21 u) →ₗ[k] normalizedCobLengthLayer21 k u n :=
  (normalizedCobLengthLayerMk21 k u n).comp
    ((normalizedCobLengthExactCoeffRealizeNative21 u n).comp (exactWordProjection21 u n))

private theorem originalLayerWordGen_surj21 (n : ℕ) :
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

private theorem originalLayerWordGen_contractSingle21 (st : StrictMinimal (susp J) u m)
    (n : ℕ) (hn : 0<n) (w : FreeMonoid (CleanBlock21 u)) :
    let x := originalLayerWordGen21 u n (MonoidAlgebra.single w (1:k))
    let h := normalizedCobLengthLayerFirstSeparatorNative21 (k:=k) u n
    let d := normalizedCobLengthLayerD21 u st n
    h (d x) + d (h x) = x := by
  let E := normalizedCobCleanWordCoordinates21 k u
  let q := normalizedCobLengthLayerMk21 k u n
  let G := originalLayerWordGen21 (k:=k) u n
  let x := G (MonoidAlgebra.single w (1:k))
  let h := normalizedCobLengthLayerFirstSeparatorNative21 (k:=k) u n
  let d := normalizedCobLengthLayerD21 u st n
  change h (d x) + d (h x) = x
  by_cases hw : normalizedCobCleanLetterLength21 u w = n+1
  · let xs := FreeMonoid.toList w
    have hx : (xs.map fun b => b.val.val.length).sum = n+1 := hw
    let y := normalizedCobLengthCleanWordRepNative21 (k:=k) u n xs hx
    have hq : x = q y := by
      change q (normalizedCobLengthExactCoeffRealizeNative21 u n
        (exactWordProjection21 u n (MonoidAlgebra.single w (1:k)))) = q y
      apply congrArg q
      apply Subtype.ext
      change E.symm (exactWordProjection21 u n (MonoidAlgebra.single w (1:k))).val =
        normalizedCobCleanWord21 k u xs
      rw [exactWordProjection_single21,if_pos hw,normalizedCobCoordinates_single_fromOriginal21,one_smul]
    rw [hq]
    exact normalizedCobLengthLayerNativeContraction_word21 u st n hn xs hx
  · have hz : exactWordProjection21 u n (MonoidAlgebra.single w (1:k)) = 0 := by
      apply Subtype.ext
      exact (exactWordProjection_single21 (k:=k) u n w).trans (if_neg hw)
    have hq : x = 0 := by
      change q (normalizedCobLengthExactCoeffRealizeNative21 u n
        (exactWordProjection21 u n (MonoidAlgebra.single w (1:k)))) = 0
      rw [hz,map_zero,map_zero]
    simp [hq]

theorem normalizedCobLengthLayerNativeContraction21 (st : StrictMinimal (susp J) u m)
    (n : ℕ) (hn : 0<n) (x : normalizedCobLengthLayer21 k u n) :
    normalizedCobLengthLayerFirstSeparatorNative21 u n (normalizedCobLengthLayerD21 u st n x) +
      normalizedCobLengthLayerD21 u st n (normalizedCobLengthLayerFirstSeparatorNative21 u n x) = x := by
  let A := normalizedCobLengthLayer21 k u n
  let h := normalizedCobLengthLayerFirstSeparatorNative21 (k:=k) u n
  let d := normalizedCobLengthLayerD21 u st n
  let M : A →ₗ[k] A := h.comp d + d.comp h
  let G := originalLayerWordGen21 (k:=k) u n
  have hM : M.comp G = G := by
    apply Finsupp.lhom_ext
    intro w r
    have hs : (Finsupp.single w r : Words k (CleanBlock21 u)) =
        r • MonoidAlgebra.single w (1:k) := by
      rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
    change M (G (Finsupp.single w r)) = G (Finsupp.single w r)
    rw [hs,map_smul G,map_smul M]
    exact congrArg (fun z : A => r • z) (originalLayerWordGen_contractSingle21 u st n hn w)
  obtain ⟨y,rfl⟩ := originalLayerWordGen_surj21 u n x
  exact LinearMap.congr_fun hM y

#print axioms normalizedCobLengthLayerNativeContraction21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
