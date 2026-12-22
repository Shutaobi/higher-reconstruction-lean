import HigherReconstruction.DiagonalSection31CFOriginalDoubledOpenDistinct31
import HigherReconstruction.DiagonalSection31CFOriginalDoubledOpenCoordinates31

/-! All ordered non-diagonal gaps in the actual doubled open configuration
have positive Euclidean lengths, so the open coordinate vector takes
values on the unit circles and in the open ratio intervals. This is the
same coordinate vector used by the retained-label naturality theorem. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

variable {b m : ℕ}

private theorem cf31DoubleOpenRadius_pos_of_ne_zero {z : ℝ × ℝ} (h : z ≠ 0) :
    0 < radius z := by
  rcases z with ⟨u,v⟩
  change 0 < u*u + v*v
  by_cases hu : u = 0
  · have hv : v ≠ 0 := fun he => h (Prod.ext hu he)
    rw [hu,zero_mul,zero_add]
    simpa only [pow_two] using (sq_pos_of_ne_zero (a:=v) hv)
  · exact add_pos_of_pos_of_nonneg
      (by simpa only [pow_two] using (sq_pos_of_ne_zero (a:=u) hu)) (mul_self_nonneg v)

theorem cf31DoubleOpenGap_radius_pos (U : CFConfPlus31 ℝ b m) (p : CFDoubleOpenPair31 b m) :
    0 < radius (cf31DoubleOpenGap U p) := by
  apply cf31DoubleOpenRadius_pos_of_ne_zero
  change cf31DoubleOpenPoint U p.val.1 - cf31DoubleOpenPoint U p.val.2 ≠ 0
  exact sub_ne_zero.mpr (fun h => p.property (cf31DoubleOpenPoint_injective U h))

theorem cf31DoubleOpenCoordinates_direction_radius (U : CFConfPlus31 ℝ b m)
    (p : CFDoubleOpenPair31 b m) : radius ((cf31DoubleOpenCoordinates U).1 p) = 1 :=
  cf31UnitPhase_radius _ (cf31DoubleOpenGap_radius_pos U p)

theorem cf31DoubleOpenCoordinates_reparamRatio_mem (U : CFConfPlus31 ℝ b m)
    (p q : CFDoubleOpenPair31 b m) : (cf31DoubleOpenCoordinates U).2 p q ∈ Set.Ioo (0:ℝ) 1 := by
  let L := Real.sqrt (radius (cf31DoubleOpenGap U p))
  let M := Real.sqrt (radius (cf31DoubleOpenGap U q))
  have hL : 0 < L := Real.sqrt_pos.2 (cf31DoubleOpenGap_radius_pos U p)
  have hM : 0 < M := Real.sqrt_pos.2 (cf31DoubleOpenGap_radius_pos U q)
  have hsum : 0 < L + M := add_pos hL hM
  change 0 < L / (L + M) ∧ L / (L+M) < 1
  refine ⟨div_pos hL hsum, (div_lt_iff₀ hsum).2 ?_⟩
  rw [one_mul]
  exact lt_add_of_pos_right L hM

#print axioms cf31DoubleOpenGap_radius_pos
#print axioms cf31DoubleOpenCoordinates_direction_radius
#print axioms cf31DoubleOpenCoordinates_reparamRatio_mem
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
