import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayer21

/-! Reflect equality in the actual original length layer back to
membership of the representative difference in F_n. This is
independent of the separator map and of the contraction identity. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarVariation BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobLengthLayer_mk_eq_iff_sub_mem21 (n : ℕ)
    (x y : normalizedCobLengthAtMost21 k u (n+1)) :
    normalizedCobLengthLayerMk21 k u n x = normalizedCobLengthLayerMk21 k u n y ↔
      x.val-y.val ∈ normalizedCobLengthAtMost21 k u n := by
  constructor
  · intro h
    let q : normalizedCobLengthAtMost21 k u (n+1) →ₗ[k] normalizedCobLengthLayer21 k u n :=
      normalizedCobLengthLayerMk21 k u n
    have hz : q (x-y) = 0 := (map_sub q x y).trans (sub_eq_zero.mpr h)
    exact (normalizedCobLengthLayer_mk_eq_zero21 u n (x-y)).mp hz
  · exact normalizedCobLengthLayer_eq_of_sub_mem21 u n x y

variable {m : Ops k (Sigma J)}

theorem normalizedCobLengthLayerD_mk_eq_zero_iff21 (st : StrictMinimal (susp J) u m) (n : ℕ)
    (x : normalizedCobLengthAtMost21 k u (n+1)) :
    normalizedCobLengthLayerD21 u st n (normalizedCobLengthLayerMk21 k u n x) = 0 ↔
      normalizedCobDifferential21 u st x.val ∈ normalizedCobLengthAtMost21 k u n := by
  rw [normalizedCobLengthLayerD_mk21 u st n x]
  have h := normalizedCobLengthLayer_mk_eq_zero21 u n (normalizedCobLengthDOn21 u st (n+1) x)
  rw [normalizedCobLengthDOn_read21 u st (n+1) x] at h
  exact h

#print axioms normalizedCobLengthLayer_mk_eq_iff_sub_mem21
#print axioms normalizedCobLengthLayerD_mk_eq_zero_iff21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
