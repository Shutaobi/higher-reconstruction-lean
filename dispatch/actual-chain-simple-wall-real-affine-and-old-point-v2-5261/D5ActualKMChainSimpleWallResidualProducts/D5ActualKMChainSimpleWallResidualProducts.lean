import D5ActualKMChainSimpleWallParameter
import D5GeoKMUniversalResidualRatioValues

/-! The actual prefix and suffix used by the old X′ and Y′ maps
vanish on the appropriate side of the adjacent original wall. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

private theorem originalPrefix_literal (r : Fin 5) :
    prefixAt K r =
      (if 0 < r then ell K 0 else 1) * (if 1 < r then ell K 1 else 1) *
      (if 2 < r then ell K 2 else 1) * (if 3 < r then ell K 3 else 1) *
      (if 4 < r then ell K 4 else 1) := rfl

private theorem originalPrefix_succ (j : Fin 4) :
    prefixAt K j.succ = prefixAt K j.castSucc * ell K j.castSucc := by
  simp only [originalPrefix_literal]
  fin_cases j <;> simp (disch := decide)

theorem actualKMChainSimpleWallCoeff_prefix_right (j : Fin 4) :
    actualKMChainSimpleWallCoeff K j (prefixAt K j.succ) = 0 := by
  rw [originalPrefix_succ, map_mul, actualKMChainSimpleWallCoeff_left_factor, mul_zero]

theorem actualKMChainSimpleWallCoeff_suffix_left (j : Fin 4) :
    actualKMChainSimpleWallCoeff K j (suffixAt K j.castSucc) = 0 := by
  have h := congrArg (actualKMChainSimpleWallCoeff K j)
    (pivot_cartan_tail_left K j.castSucc j.succ (Fin.castSucc_lt_succ j))
  simpa only [map_mul, actualKMChainSimpleWallCoeff_right_factor, zero_mul] using h.symm

#print axioms actualKMChainSimpleWallCoeff_prefix_right
#print axioms actualKMChainSimpleWallCoeff_suffix_left
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
