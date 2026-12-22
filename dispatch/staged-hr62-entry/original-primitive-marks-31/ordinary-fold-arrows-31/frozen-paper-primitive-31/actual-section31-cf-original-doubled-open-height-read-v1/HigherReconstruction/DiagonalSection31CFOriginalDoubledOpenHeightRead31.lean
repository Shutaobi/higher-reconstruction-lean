import HigherReconstruction.DiagonalSection31CFOriginalDoubledOpenRange31

/-! In Kontsevich's doubled open configuration, the two labels of
the first aerial point provide the reference length used by the old
positive-affine chart. Read this quotient from one actual reparameterized
ratio coordinate. No closure or dense inclusion is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

variable {b m : ℕ}

def cf31DoubleOpenHeightPair (b m : ℕ) : CFDoubleOpenPair31 b m :=
  ⟨(.inl 0, .inr (.inl 0)), by intro h; cases h⟩

theorem cf31DoubleOpenHeightGap_read (U : CFConfPlus31 ℝ b m) :
    cf31DoubleOpenGap U (cf31DoubleOpenHeightPair b m) = (0, 2 * (U.air 0).2) := by
  apply Prod.ext
  · change (U.air 0).1 - (U.air 0).1 = 0
    exact sub_self _
  · change (U.air 0).2 - (-(U.air 0).2) = 2 * (U.air 0).2
    ring

theorem cf31DoubleOpenHeightLength_read (U : CFConfPlus31 ℝ b m) :
    Real.sqrt (radius (cf31DoubleOpenGap U (cf31DoubleOpenHeightPair b m))) =
      2 * (U.air 0).2 := by
  rw [cf31DoubleOpenHeightGap_read]
  change Real.sqrt (0 * 0 + (2 * (U.air 0).2) * (2 * (U.air 0).2)) = 2 * (U.air 0).2
  rw [zero_mul, zero_add, ← pow_two, Real.sqrt_sq_eq_abs,
    abs_of_pos (mul_pos (show (0:ℝ) < 2 by norm_num) (U.positive 0))]

/-- Reading the ratio against the fixed height pair yields the length
of this gap in the original first-aerial-normalized units. -/
theorem cf31DoubleOpenHeightRatio_read (U : CFConfPlus31 ℝ b m) (p : CFDoubleOpenPair31 b m) :
    let r := (cf31DoubleOpenCoordinates U).2 p (cf31DoubleOpenHeightPair b m)
    2 * r / (1 - r) = Real.sqrt (radius (cf31DoubleOpenGap U p)) / (U.air 0).2 := by
  let q := cf31DoubleOpenHeightPair b m
  let r := (cf31DoubleOpenCoordinates U).2 p q
  let L := Real.sqrt (radius (cf31DoubleOpenGap U p))
  let h := (U.air 0).2
  change 2 * r / (1 - r) = L / h
  have hh : 0 < h := U.positive 0
  have hL : 0 < L := Real.sqrt_pos.2 (cf31DoubleOpenGap_radius_pos U p)
  have hd : 0 < L + 2 * h := add_pos hL (mul_pos (by norm_num) hh)
  have hr : r < 1 := (cf31DoubleOpenCoordinates_reparamRatio_mem U p q).2
  have hden : 0 < 1 - r := sub_pos.mpr hr
  have er : r = L / (L + 2 * h) := by
    change L / (L + Real.sqrt (radius (cf31DoubleOpenGap U q))) = L / (L + 2 * h)
    rw [cf31DoubleOpenHeightLength_read U]
  have e : r * (L + 2 * h) = L := (eq_div_iff hd.ne').1 er
  apply (div_eq_div_iff hden.ne' hh.ne').2
  linear_combination e

#print axioms cf31DoubleOpenHeightGap_read
#print axioms cf31DoubleOpenHeightLength_read
#print axioms cf31DoubleOpenHeightRatio_read
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
