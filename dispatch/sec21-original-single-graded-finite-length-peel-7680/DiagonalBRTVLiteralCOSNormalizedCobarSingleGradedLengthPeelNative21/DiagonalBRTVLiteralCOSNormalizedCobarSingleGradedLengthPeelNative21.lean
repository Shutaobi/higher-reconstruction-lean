import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerNativeContraction21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorIntegralDegree21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFiniteGradedLengthPeel21

/-! One peel in the literal original length filtration. Descend and
reflect along the same q used by the contraction, then take the actual
integer degree of the native separator as the primitive degree. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobLengthPeelNative_residual21 (st : StrictMinimal (susp J) u m)
    (n : ℕ) (hn : 0<n) (x : normalizedCobLengthAtMost21 k u (n+1))
    (hdx : normalizedCobDifferential21 u st x.val ∈ normalizedCobLengthAtMost21 k u n) :
    x.val-normalizedCobDifferential21 u st (normalizedCobFirstSeparatorOnQ21 k u x.val) ∈
      normalizedCobLengthAtMost21 k u n := by
  let L := normalizedCobLengthLayer21 k u n
  let q := normalizedCobLengthLayerMk21 k u n
  let H := normalizedCobLengthLayerFirstSeparatorNative21 (k:=k) u n
  let D := normalizedCobLengthLayerD21 u st n
  let f := normalizedCobFirstSeparatorLengthOn21 (k:=k) u (n+1)
  let a := normalizedCobLengthDOn21 u st (n+1)
  have hDm (y : normalizedCobLengthAtMost21 k u (n+1)) : D (q y) = q (a y) :=
    normalizedCobLengthLayerD_mk21 u st n y
  have ha : (a x).val = normalizedCobDifferential21 u st x.val :=
    normalizedCobLengthDOn_read21 u st (n+1) x
  have hl : (a x).val ∈ normalizedCobLengthAtMost21 k u n := ha.symm ▸ hdx
  have hD : D (q x) = 0 :=
    (hDm x).trans ((normalizedCobLengthLayer_mk_eq_zero21 u n (a x)).mpr hl)
  have hH : H (q x) = q (f x) :=
    normalizedCobLengthLayerFirstSeparatorNative_mk21 u n x
  have hc : H (D (q x)) + D (H (q x)) = q x :=
    normalizedCobLengthLayerNativeContraction21 u st n hn (q x)
  have hDH : D (H (q x)) = q x := by
    rwa [hD,map_zero H,zero_add] at hc
  have he : q (a (f x)) = q x :=
    ((hDm (f x)).symm.trans (congrArg (fun y : L => D y) hH.symm)).trans hDH
  have hz : q (x-a (f x)) = 0 :=
    (map_sub q x (a (f x))).trans (sub_eq_zero.mpr he.symm)
  have hmem : x.val-(a (f x)).val ∈ normalizedCobLengthAtMost21 k u n :=
    (normalizedCobLengthLayer_mk_eq_zero21 u n (x-a (f x))).mp hz
  have hread : (a (f x)).val =
      normalizedCobDifferential21 u st (normalizedCobFirstSeparatorOnQ21 k u x.val) :=
    normalizedCobLengthDOn_read21 u st (n+1) (f x)
  rwa [hread] at hmem

theorem normalizedCobSingleGradedLengthPeelNative21 (st : StrictMinimal (susp J) u m) (i : ℤ) :
    normalizedCobSingleGradedLengthPeel21 u st i := by
  intro n hn x hx hdx
  refine ⟨normalizedCobFirstSeparatorOnIntegralPiece21 (k:=k) u i x,?_⟩
  rw [normalizedCobFirstSeparatorOnIntegralPiece_read21]
  exact normalizedCobLengthPeelNative_residual21 u st n hn ⟨x.val,hx⟩ hdx

#print axioms normalizedCobLengthPeelNative_residual21
#print axioms normalizedCobSingleGradedLengthPeelNative21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
