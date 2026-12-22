import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorLengthStable21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorIntegralDegree21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayer21

/-! The original H on the joint length/degree pieces. At the original
native length quotient its representative read stays in the same
length layer and in the image of the next lower integer degree.
No separate quotient or replacement separator map is defined. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

def normalizedCobLengthIntegralFiber21 (k : Type) [Field k] (u : Sigma J) (l : ℕ) (i : ℤ) :
    Submodule k (normalizedCobLengthAtMost21 k u l) :=
  (normalizedCobIntegralPiece21 k u i).comap (normalizedCobLengthAtMost21 k u l).subtype

def normalizedCobFirstSeparatorLengthIntegralOn21 (l : ℕ) (i : ℤ) :
    normalizedCobLengthIntegralFiber21 k u l i →ₗ[k] normalizedCobLengthIntegralFiber21 k u l (i-1) :=
  ((normalizedCobFirstSeparatorLengthOn21 u l).comp
    (normalizedCobLengthIntegralFiber21 k u l i).subtype).codRestrict
      (normalizedCobLengthIntegralFiber21 k u l (i-1)) (by
        intro x
        change normalizedCobFirstSeparatorOnQ21 k u x.val.val ∈ normalizedCobIntegralPiece21 k u (i-1)
        exact normalizedCobFirstSeparatorOnQ_degree21 u i
          (show x.val.val ∈ normalizedCobIntegralPiece21 k u i from x.property))

theorem normalizedCobFirstSeparatorLengthIntegral_read21 (l : ℕ) (i : ℤ)
    (x : normalizedCobLengthIntegralFiber21 k u l i) :
    (normalizedCobFirstSeparatorLengthIntegralOn21 u l i x).val.val =
      normalizedCobFirstSeparatorOnQ21 k u x.val.val := rfl

def normalizedCobLengthLayerIntegralImage21 (k : Type) [Field k] (u : Sigma J) (n : ℕ) (i : ℤ) :
    Submodule k (normalizedCobLengthLayer21 k u n) :=
  LinearMap.range ((normalizedCobLengthLayerMk21 k u n).comp
    (normalizedCobLengthIntegralFiber21 k u (n+1) i).subtype)

theorem normalizedCobFirstSeparatorLengthLayer_integralRep21 (n : ℕ) (i : ℤ)
    (x : normalizedCobLengthIntegralFiber21 k u (n+1) i) :
    normalizedCobLengthLayerMk21 k u n (normalizedCobFirstSeparatorLengthOn21 u (n+1) x.val) ∈
      normalizedCobLengthLayerIntegralImage21 k u n (i-1) :=
  ⟨normalizedCobFirstSeparatorLengthIntegralOn21 u (n+1) i x,rfl⟩

theorem normalizedCobFirstSeparatorLengthLayer_respectsRep21 (n : ℕ)
    (x y : normalizedCobLengthAtMost21 k u (n+1))
    (hxy : normalizedCobLengthLayerMk21 k u n x = normalizedCobLengthLayerMk21 k u n y) :
    normalizedCobLengthLayerMk21 k u n (normalizedCobFirstSeparatorLengthOn21 u (n+1) x) =
      normalizedCobLengthLayerMk21 k u n (normalizedCobFirstSeparatorLengthOn21 u (n+1) y) := by
  let q := normalizedCobLengthLayerMk21 k u n
  let H := normalizedCobFirstSeparatorOnQ21 k u
  have hzero : q (x-y) = 0 := (map_sub q x y).trans (sub_eq_zero.mpr hxy)
  have hlow : x.val-y.val ∈ normalizedCobLengthAtMost21 k u n :=
    (normalizedCobLengthLayer_mk_eq_zero21 u n (x-y)).mp hzero
  apply normalizedCobLengthLayer_eq_of_sub_mem21
  change H x.val - H y.val ∈ normalizedCobLengthAtMost21 k u n
  rw [← map_sub H]
  exact normalizedCobFirstSeparatorOnQ_length21 u n hlow

#print axioms normalizedCobFirstSeparatorLengthIntegral_read21
#print axioms normalizedCobFirstSeparatorLengthLayer_integralRep21
#print axioms normalizedCobFirstSeparatorLengthLayer_respectsRep21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
