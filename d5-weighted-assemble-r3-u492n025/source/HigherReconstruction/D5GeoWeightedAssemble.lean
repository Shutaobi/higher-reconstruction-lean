import HigherReconstruction.D5GeoFiniteWeighted

/-! Assemble exact homogeneous native source polynomials by coefficients.
Every finite truncation approximates the assembly in the literal 8/4/6
weighted order, and the actual D5 cover sees the chosen finite images
on their own slices. No existence of global lifts or completed iso. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.WeightedAssemble
open Chart (Axis Ring3)
open CovariantChart
open FiniteWeighted (sourceWeights coverWeights)
open OrbitPolynomial (readPolynomial)
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

local notation "A₀" => MvPolynomial Axis K
local notation "S₀" => CoverSeries K

/-- Choose one coefficient from its own source weight, not a sum with
undischarged infinite support. -/
def assemble (q : ℕ → A₀) : Ring3 K :=
  fun e => MvPolynomial.coeff e (q (Finsupp.weight sourceWeights e))

private theorem assemble_coeff (q : ℕ → A₀) (e : Axis →₀ ℕ) :
    MvPowerSeries.coeff e (assemble q) =
      MvPolynomial.coeff e (q (Finsupp.weight sourceWeights e)) := rfl

private theorem off_weight {p : A₀} {n : ℕ}
    (hp : ∀ e ∈ p.support, Finsupp.weight sourceWeights e = n)
    (e : Axis →₀ ℕ) (he : Finsupp.weight sourceWeights e ≠ n) :
    MvPolynomial.coeff e p = 0 := by
  by_contra hz
  exact he (hp e (MvPolynomial.mem_support_iff.mpr hz))

/-- At the selected weight the original finite polynomial is recovered. -/
theorem source_slice (q : ℕ → A₀)
    (hq : ∀ n, ∀ e ∈ (q n).support, Finsupp.weight sourceWeights e = n) (n : ℕ) :
    MvPowerSeries.weightedHomogeneousComponent sourceWeights n (assemble q) =
      ((q n : A₀) : Ring3 K) := by
  apply MvPowerSeries.ext
  intro e
  rw [MvPowerSeries.coeff_weightedHomogeneousComponent, assemble_coeff, MvPolynomial.coeff_coe]
  by_cases he : Finsupp.weight sourceWeights e = n
  · rw [if_pos he,he]
  · rw [if_neg he,off_weight (hq n) e he]

def partialSum (q : ℕ → A₀) (n : ℕ) : A₀ :=
  ∑ j ∈ Finset.range n, q j

private theorem partial_coeff (q : ℕ → A₀)
    (hq : ∀ n, ∀ e ∈ (q n).support, Finsupp.weight sourceWeights e = n)
    (n : ℕ) (e : Axis →₀ ℕ) (he : Finsupp.weight sourceWeights e < n) :
    MvPowerSeries.coeff e ((partialSum q n : A₀) : Ring3 K) =
      MvPowerSeries.coeff e (assemble q) := by
  rw [MvPolynomial.coeff_coe, partialSum, MvPolynomial.coeff_sum, assemble_coeff]
  refine Finset.sum_eq_single_of_mem (Finsupp.weight sourceWeights e) (Finset.mem_range.mpr he) ?_
  intro k _ hk
  exact off_weight (hq k) e (Ne.symm hk)

/-- Deleting components of weight at least n changes no coefficient
of weight below n. This is a native power series order bound. -/
theorem truncation_order (q : ℕ → A₀)
    (hq : ∀ n, ∀ e ∈ (q n).support, Finsupp.weight sourceWeights e = n) (n : ℕ) :
    n ≤ MvPowerSeries.weightedOrder sourceWeights
      (assemble q - ((partialSum q n : A₀) : Ring3 K)) := by
  apply MvPowerSeries.nat_le_weightedOrder
  intro e he
  rw [map_sub,partial_coeff q hq n e he,sub_self]

/-- Read the assembled series via the original D5 quotient. -/
def assembleClass (q : ℕ → A₀) : Fibre.RingOf (Surface.surf : Ring3 K) :=
  Ideal.Quotient.mkₐ K (Ideal.span {(Surface.surf : Ring3 K)}) (assemble q)

/-- Actual compatibility: in cover weight n the same original central
substitution reads precisely the image of q n. -/
theorem cover_slice [CharZero K] (ι : K) (hi : ι^2 = -1) (q : ℕ → A₀)
    (hq : ∀ n, ∀ e ∈ (q n).support, Finsupp.weight sourceWeights e = n) (n : ℕ) :
    MvPowerSeries.weightedHomogeneousComponent coverWeights n
        (onCentral ι hi (assembleClass q)) =
      onCentral ι hi (readPolynomial (q n)) := by
  change MvPowerSeries.weightedHomogeneousComponent coverWeights n (ambient ι (assemble q)) =
    ambient ι ((q n : A₀) : Ring3 K)
  rw [← FiniteWeighted.ambient_component,source_slice q hq n]

#print axioms source_slice
#print axioms truncation_order
#print axioms cover_slice

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.WeightedAssemble
end
