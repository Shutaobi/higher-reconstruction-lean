import HigherReconstruction.D5GeoFiniteWeighted

/-! A formal cover series has genuine finite total-degree slices.
For the two actual generator substitutions, fixedness holds on every
such slice. This module does not choose any source preimages. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.CoverFiniteSlice
open CovariantChart
open FiniteWeighted (coverWeights)
open ReflectionCoeff (swapped)
universe u
variable {K : Type u} [Field K]

abbrev Index := Bool →₀ ℕ
local notation "S₀" => CoverSeries K
local notation "P₀" => MvPolynomial Bool K

private theorem nonzero_weight (j : Bool) : coverWeights j ≠ 0 :=
  one_ne_zero

private def available (n : ℕ) : Finset Index :=
  (Finsupp.finite_of_nat_weight_le coverWeights nonzero_weight n).toFinset

private theorem supported (n : ℕ) (f : S₀) (d : Index)
    (h : MvPowerSeries.coeff d (MvPowerSeries.weightedHomogeneousComponent coverWeights n f) ≠ 0) :
    d ∈ available n := by
  have w : Finsupp.weight coverWeights d = n := by
    by_contra hn
    rw [MvPowerSeries.coeff_weightedHomogeneousComponent,if_neg hn] at h
    exact h rfl
  unfold available
  exact (Finsupp.finite_of_nat_weight_le coverWeights nonzero_weight n).mem_toFinset.mpr
    (show d ∈ {e : Index | Finsupp.weight coverWeights e ≤ n} from le_of_eq w)

/-- The actual total-degree n slice, as a finite polynomial. -/
def polynomialSlice (n : ℕ) (f : S₀) : P₀ :=
  Finsupp.onFinset (available n)
    (fun d => MvPowerSeries.coeff d (MvPowerSeries.weightedHomogeneousComponent coverWeights n f))
    (supported n f)

/-- The power-series inclusion reads the actual slice, not just an
arbitrary polynomial satisfying the same fixedness constraints. -/
theorem polynomialSlice_coe (n : ℕ) (f : S₀) :
    (polynomialSlice n f : S₀) = MvPowerSeries.weightedHomogeneousComponent coverWeights n f := by
  apply MvPowerSeries.ext
  intro d
  exact (MvPolynomial.coeff_coe (polynomialSlice n f) d).trans rfl

private theorem swap_weight (d : Index) :
    Finsupp.weight coverWeights (swapped d) = Finsupp.weight coverWeights d := by
  have hd : d = Finsupp.single false (d false) + Finsupp.single true (d true) := by
    ext j
    cases j <;> simp
  calc
    _ = d true + d false := by
      simp only [ReflectionCoeff.swapped,map_add,Finsupp.weight_single,
        coverWeights,Nat.nsmul_eq_mul,mul_one]
    _ = d false + d true := Nat.add_comm _ _
    _ = _ := by
      conv_rhs => rw [hd]
      simp only [map_add,Finsupp.weight_single,coverWeights,Nat.nsmul_eq_mul,mul_one]

/-- Exact diagonal rotation preserves the ordinary cover weight. -/
theorem rotation_slice (a b : K) (f : S₀) (n : ℕ) :
    rotation a b (MvPowerSeries.weightedHomogeneousComponent coverWeights n f) =
      MvPowerSeries.weightedHomogeneousComponent coverWeights n (rotation a b f) := by
  apply MvPowerSeries.ext
  intro d
  rw [RotationCoeff.rotation_coeff a b (MvPowerSeries.weightedHomogeneousComponent coverWeights n f) d,
      MvPowerSeries.coeff_weightedHomogeneousComponent coverWeights n d f,
      MvPowerSeries.coeff_weightedHomogeneousComponent coverWeights n d (rotation a b f),
      RotationCoeff.rotation_coeff a b f d]
  by_cases h : Finsupp.weight coverWeights d = n <;> simp [h]

/-- Exact signed swapping also preserves the ordinary cover weight. -/
theorem reflection_slice (f : S₀) (n : ℕ) :
    reflection (MvPowerSeries.weightedHomogeneousComponent coverWeights n f) =
      MvPowerSeries.weightedHomogeneousComponent coverWeights n (reflection f) := by
  apply MvPowerSeries.ext
  intro d
  rw [ReflectionCoeff.reflection_coeff (MvPowerSeries.weightedHomogeneousComponent coverWeights n f) d,
      MvPowerSeries.coeff_weightedHomogeneousComponent coverWeights n (swapped d) f,
      MvPowerSeries.coeff_weightedHomogeneousComponent coverWeights n d (reflection f),
      ReflectionCoeff.reflection_coeff f d,swap_weight]
  by_cases h : Finsupp.weight coverWeights d = n <;> simp [h]

/-- A genuine fixed formal series gives an explicit finite fixed
polynomial at each degree, with the same full slice. -/
theorem finite_fixed_slice (a b : K) (f : S₀) (n : ℕ)
    (hr : rotation a b f=f) (hs : reflection f=f) :
    ∃ p : P₀, (p:S₀)=MvPowerSeries.weightedHomogeneousComponent coverWeights n f ∧
      rotation a b (p:S₀)=(p:S₀) ∧ reflection (p:S₀)=(p:S₀) ∧
      MvPowerSeries.IsWeightedHomogeneous coverWeights (p:S₀) n := by
  refine ⟨polynomialSlice n f,polynomialSlice_coe n f,?_,?_,?_⟩
  · rw [polynomialSlice_coe,rotation_slice,hr]
  · rw [polynomialSlice_coe,reflection_slice,hs]
  · rw [polynomialSlice_coe]
    exact MvPowerSeries.isWeightedHomogeneous_weightedHomogeneousComponent coverWeights f n

#print axioms polynomialSlice_coe
#print axioms rotation_slice
#print axioms reflection_slice
#print axioms finite_fixed_slice

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.CoverFiniteSlice
end
