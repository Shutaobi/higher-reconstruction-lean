import HigherReconstruction.CompletedMixedCoordinates

/-!
# Corrected differential weights lift along the literal coefficient section

The d on each corrected contraction has coefficient u g_i(y), so not
merely its specialization but the coefficient itself belongs to the
exact section k[[y]][u±¹] → S. This is needed to lift c-only cycles.
-/

namespace HigherReconstruction.CorrectedWeightSection

open MvPowerSeries CompletedDiagonalFormal CompletedDiagonalSpecialization
open CompletedDiagonalCliffordMap CompletedMixedCoordinates FormalDiagonalHessian
open FormalDiagonalSubstitution FormalDiagonalCoordinates FormalSeriesPartial SpecializedDiagonalWeights

noncomputable section

variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

omit [CharZero k] [Fintype I] in
theorem embedPotential_partial (F : P k I) (i : I) :
    coordDeriv (R := Periodic k) i (embedPotential F) =
      embedPotential (coordDeriv (R := k) i F) := by
  apply MvPowerSeries.ext
  intro m
  simp only [embedPotential, coeff_map, coeff_partial, map_mul, map_natCast]

omit [CharZero k] [DecidableEq I] in
theorem baseLift_eq (F : P k I) :
    baseLift F = subst (R := Periodic k) (y (R := Periodic k) (I := I)) (embedPotential F) := by
  change liftY (R := Periodic k) (I := I)
    (MvPowerSeries.map (AddMonoidAlgebra.singleZeroRingHom : k →+* Periodic k) F) = _
  have h : MvPowerSeries.map (AddMonoidAlgebra.singleZeroRingHom : k →+* Periodic k) F = embedPotential F := by
    apply MvPowerSeries.ext
    intro m
    rw [embedPotential, coeff_map, coeff_map]
    rfl
  rw [h, liftY, substAlgHom_apply]

omit [CharZero k] in
theorem sectionMap_weight (F : P k I) (i : Option I) :
    sectionMap (diagonalWeight F i) = period * gTuple (embedPotential F) i := by
  cases i with
  | none =>
    rw [diagonalWeight, sectionMap, AddMonoidAlgebra.mapRangeRingHom_single, baseLift_eq]
    change AddMonoidAlgebra.single (1 : ℤ) (subst y (embedPotential F)) =
      AddMonoidAlgebra.single 1 1 * AddMonoidAlgebra.single 0 (subst y (embedPotential F))
    rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  | some i =>
    rw [diagonalWeight, sectionMap, AddMonoidAlgebra.mapRangeRingHom_single,
      baseLift_eq, ← embedPotential_partial]
    change AddMonoidAlgebra.single (1 : ℤ)
        (subst y (coordDeriv (R := Periodic k) i (embedPotential F))) =
      AddMonoidAlgebra.single 1 1 *
        AddMonoidAlgebra.single 0 (subst y (coordDeriv (R := Periodic k) i (embedPotential F)))
    rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

theorem correctedRow_exact (F : P k I) (i : Option I) :
    correctedRow F i = sectionMap (diagonalWeight F i) := by
  rw [sectionMap_weight]
  simp only [correctedRow, symbolWeight, weight_apply, shifted_apply,
    zero_sub, map_neg, map_smul, LinearMap.proj_apply, corr_basis, smul_eq_mul]
  rw [bTuple_decompose]
  ring

theorem finiteRow_in_section (F : P k I) (i : CompletedMixedCoordinates.Index I) :
    sectionMap (specialize (finiteRow F i)) = finiteRow F i := by
  change sectionMap (specialize (correctedRow F ((enumeration I).symm i))) = _
  rw [correctedRow_exact, specialize_section]
  exact (correctedRow_exact F _).symm

#print axioms embedPotential_partial
#print axioms sectionMap_weight
#print axioms correctedRow_exact
#print axioms finiteRow_in_section

end

end HigherReconstruction.CorrectedWeightSection

