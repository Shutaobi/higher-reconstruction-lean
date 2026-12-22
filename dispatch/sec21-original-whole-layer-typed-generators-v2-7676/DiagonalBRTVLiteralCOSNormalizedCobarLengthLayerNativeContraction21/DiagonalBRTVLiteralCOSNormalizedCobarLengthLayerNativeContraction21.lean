import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerNativeGenerators21

/-! The actual length layer contraction, using the already isolated
native word generators. The endomorphism comparison on free coordinates
is proved with an abstract linear codomain to keep quotient conversion
out of the finite-support argument. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

private theorem nativeLayer_linear_of_word_generators21 {A W : Type}
    [AddCommMonoid A] [Module k A] (G : Words k W →ₗ[k] A) (M : A →ₗ[k] A)
    (surj : Function.Surjective G)
    (h : ∀ w : FreeMonoid W,
      M (G (MonoidAlgebra.single w (1:k))) = G (MonoidAlgebra.single w (1:k)))
    (x : A) : M x = x := by
  have hM : M.comp G = G := by
    apply Finsupp.lhom_ext
    intro w r
    have hs : (Finsupp.single w r : Words k W) =
        r • MonoidAlgebra.single w (1:k) := by
      rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
    change M (G (Finsupp.single w r)) = G (Finsupp.single w r)
    rw [hs,map_smul G,map_smul M]
    exact congrArg (fun z : A => r • z) (h w)
  obtain ⟨y,rfl⟩ := surj x
  exact LinearMap.congr_fun hM y

private theorem nativeLayer_comp_sum_apply21 {A : Type}
    [AddCommMonoid A] [Module k A] (H D : A →ₗ[k] A) (x : A) :
    (H.comp D + D.comp H) x = H (D x) + D (H x) := rfl

private def nativeLayerHDpDH21 (st : StrictMinimal (susp J) u m) (n : ℕ) :
    normalizedCobLengthLayer21 k u n →ₗ[k] normalizedCobLengthLayer21 k u n := by
  let A := normalizedCobLengthLayer21 k u n
  let H : A →ₗ[k] A := normalizedCobLengthLayerFirstSeparatorNative21 (k:=k) u n
  let D : A →ₗ[k] A := normalizedCobLengthLayerD21 (k:=k) u st n
  exact H.comp D + D.comp H

private theorem nativeLayerHDpDH_single21 (st : StrictMinimal (susp J) u m)
    (n : ℕ) (hn : 0<n) (w : FreeMonoid (CleanBlock21 u)) :
    nativeLayerHDpDH21 u st n
      (originalLayerWordGen21 (k:=k) u n (MonoidAlgebra.single w (1:k))) =
        originalLayerWordGen21 (k:=k) u n (MonoidAlgebra.single w (1:k)) := by
  let A := normalizedCobLengthLayer21 k u n
  let M : A →ₗ[k] A := nativeLayerHDpDH21 u st n
  let G : Words k (CleanBlock21 u) →ₗ[k] A := originalLayerWordGen21 u n
  let a : A := G (MonoidAlgebra.single w (1:k))
  change M a = a
  by_cases hw : normalizedCobCleanLetterLength21 u w = n+1
  · let q := normalizedCobLengthLayerMk21 k u n
    let H : A →ₗ[k] A := normalizedCobLengthLayerFirstSeparatorNative21 (k:=k) u n
    let D : A →ₗ[k] A := normalizedCobLengthLayerD21 (k:=k) u st n
    let y : A := q (normalizedCobLengthCleanWordRepNative21 (k:=k) u n (FreeMonoid.toList w) hw)
    have hy : a = y := originalLayerWordGen_single_exact21 u n w hw
    have hword : H (D y) + D (H y) = y :=
      normalizedCobLengthLayerNativeContraction_word21 u st n hn (FreeMonoid.toList w) hw
    have hread : M y = H (D y) + D (H y) := nativeLayer_comp_sum_apply21 H D y
    exact (congrArg M hy).trans (hread.trans (hword.trans hy.symm))
  · have hz : a = 0 := originalLayerWordGen_single_off21 u n w hw
    exact (congrArg M hz).trans ((map_zero M).trans hz.symm)

theorem normalizedCobLengthLayerNativeContraction21 (st : StrictMinimal (susp J) u m)
    (n : ℕ) (hn : 0<n) (x : normalizedCobLengthLayer21 k u n) :
    let A := normalizedCobLengthLayer21 k u n
    let H : A →ₗ[k] A := normalizedCobLengthLayerFirstSeparatorNative21 (k:=k) u n
    let D : A →ₗ[k] A := normalizedCobLengthLayerD21 (k:=k) u st n
    H (D x) + D (H x) = x := by
  let A := normalizedCobLengthLayer21 k u n
  let H : A →ₗ[k] A := normalizedCobLengthLayerFirstSeparatorNative21 (k:=k) u n
  let D : A →ₗ[k] A := normalizedCobLengthLayerD21 (k:=k) u st n
  let M : A →ₗ[k] A := nativeLayerHDpDH21 u st n
  let G : Words k (CleanBlock21 u) →ₗ[k] A := originalLayerWordGen21 u n
  have hm : M x = x := nativeLayer_linear_of_word_generators21 G M
    (originalLayerWordGen_surj21 u n) (nativeLayerHDpDH_single21 u st n hn) x
  change H (D x) + D (H x) = x
  exact (nativeLayer_comp_sum_apply21 H D x).symm.trans hm

#print axioms normalizedCobLengthLayerNativeContraction21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
