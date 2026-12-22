import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerFirstSeparator21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorLengthStable21

/-! The original first-separator map preserves every length bound.
Its value on the actual quotient is the representative value of
that same map, not just a matching map of unfiltered coordinates. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobLengthExactCoeffRealize_section21 (n : ℕ) (y : normalizedCobExactCoefficients21 k u n) :
    normalizedCobLengthCoefficientRead21 u n (normalizedCobLengthExactCoeffRealize21 u n y) = y := by
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  have he : normalizedCobCleanWordCoordinates21 k u (normalizedCobLengthExactCoeffRealize21 u n y).val =
      y.val := (normalizedCobCleanWordCoordinates21 k u).apply_symm_apply y.val
  rw [normalizedCobLengthCoefficientRead_coeff21,he]
  by_cases hw : normalizedCobCleanLetterLength21 u w = n+1
  · exact if_pos hw
  · exact (if_neg hw).trans (((Finsupp.mem_supported' k y.val).mp y.property w hw).symm)

private theorem exactRead_subRealize_lower21 (n : ℕ) (x : normalizedCobLengthAtMost21 k u (n+1)) :
    x.val - (normalizedCobLengthExactCoeffRealize21 u n (normalizedCobLengthCoefficientRead21 u n x)).val ∈
      normalizedCobLengthAtMost21 k u n := by
  let read := normalizedCobLengthCoefficientRead21 (k:=k) u n
  let a := normalizedCobLengthExactCoeffRealize21 (k:=k) u n (read x)
  have hr : read a = read x := normalizedCobLengthExactCoeffRealize_section21 u n (read x)
  have h : read (x-a) = 0 := (map_sub read x a).trans (by rw [hr,sub_self])
  have hm : x-a ∈ LinearMap.ker (normalizedCobLengthCoefficientRead21 (k:=k) u n) := LinearMap.mem_ker.mpr h
  rw [normalizedCobLengthCoefficientRead_ker21] at hm
  exact hm

theorem normalizedCobLengthLayerRealize_readMk21 (n : ℕ) (x : normalizedCobLengthAtMost21 k u (n+1)) :
    normalizedCobLengthLayerMk21 k u n (normalizedCobLengthExactCoeffRealize21 u n
      (normalizedCobLengthCoefficientRead21 u n x)) = normalizedCobLengthLayerMk21 k u n x :=
  (normalizedCobLengthLayer_eq_of_sub_mem21 u n x _ (exactRead_subRealize_lower21 u n x)).symm

theorem normalizedCobLengthLayerFirstSeparator_mk21 (n : ℕ) (x : normalizedCobLengthAtMost21 k u (n+1)) :
    normalizedCobLengthLayerFirstSeparator21 u n (normalizedCobLengthLayerMk21 k u n x) =
      normalizedCobLengthLayerMk21 k u n (normalizedCobFirstSeparatorLengthOn21 u (n+1) x) := by
  let H := normalizedCobFirstSeparatorOnQ21 k u
  let E := normalizedCobCleanWordCoordinates21 k u
  let f := normalizedCobFirstSeparatorLengthOn21 (k:=k) u (n+1)
  let r := normalizedCobLengthCoefficientRead21 u n x
  let a := normalizedCobLengthExactCoeffRealize21 u n r
  let q := normalizedCobLengthLayerMk21 k u n
  have hsub : (f x).val - (f a).val ∈ normalizedCobLengthAtMost21 k u n := by
    change H x.val - H a.val ∈ normalizedCobLengthAtMost21 k u n
    rw [← map_sub H]
    exact normalizedCobFirstSeparatorOnQ_length21 u n (exactRead_subRealize_lower21 u n x)
  have hq : q (f x) = q (f a) := normalizedCobLengthLayer_eq_of_sub_mem21 u n (f x) (f a) hsub
  have ha : f a = normalizedCobLengthExactCoeffRealize21 u n (normalizedCobFirstSeparatorExact21 u n r) := by
    apply Subtype.ext
    apply E.injective
    change E (H (E.symm r.val)) = E (E.symm (normalizedCobFirstSeparatorExact21 u n r).val)
    simp only [normalizedCobFirstSeparatorOnQ_coordinates21,AlgEquiv.apply_symm_apply]
    exact (normalizedCobFirstSeparatorExact_read21 u n r).symm
  change q (normalizedCobLengthExactCoeffRealize21 u n
    (normalizedCobFirstSeparatorExact21 u n (normalizedCobLengthLayerCoeffView21 u n (q x)))) = q (f x)
  rw [normalizedCobLengthLayerCoeffView_mk21,hq,ha]

#print axioms normalizedCobLengthExactCoeffRealize_section21
#print axioms normalizedCobLengthLayerRealize_readMk21
#print axioms normalizedCobLengthLayerFirstSeparator_mk21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
