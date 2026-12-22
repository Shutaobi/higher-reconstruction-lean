import HigherReconstruction.D5GeoFiniteWeighted
import HigherReconstruction.D5GeoSourceNormal

/-! Source slices are literal finite homogeneous polynomials at the
8/4/6 weights. The accepted finite kernel therefore kills their exact
quotient classes if the original cover image is zero. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SourceFiniteSlice
open Chart (Axis Ring3)
open CovariantChart (ambient onCentral)
open FiniteWeighted (sourceWeights)
universe u
variable {K : Type u} [Field K]

local notation "S₀" => Ring3 K
local notation "A₀" => MvPolynomial Axis K
local notation "part" => MvPowerSeries.weightedHomogeneousComponent sourceWeights

private theorem weights_nonzero (j : Axis) : sourceWeights j ≠ 0 := by
  cases j <;> decide

private theorem finite_exponents (n : ℕ) : {e : Axis →₀ ℕ | Finsupp.weight sourceWeights e ≤ n}.Finite := by
  letI : Fintype Axis := ⟨{Axis.x,Axis.u,Axis.z},fun j => by cases j <;> simp⟩
  exact Finsupp.finite_of_nat_weight_le sourceWeights weights_nonzero n

private def available (n : ℕ) : Finset (Axis →₀ ℕ) := (finite_exponents n).toFinset

private theorem live_is_weight {f : S₀} {d : Axis →₀ ℕ} {n : ℕ}
    (h : MvPowerSeries.coeff d (part n f) ≠ 0) : Finsupp.weight sourceWeights d = n := by
  by_contra hn
  rw [MvPowerSeries.coeff_weightedHomogeneousComponent,if_neg hn] at h
  exact h rfl

private theorem supported (n : ℕ) (f : S₀) (d : Axis →₀ ℕ)
    (h : MvPowerSeries.coeff d (part n f) ≠ 0) : d ∈ available n :=
  (finite_exponents n).mem_toFinset.mpr (le_of_eq (live_is_weight h))

/-- Native coefficient model of the finite source polynomial at weight n. -/
def polynomialSlice (n : ℕ) (f : S₀) : A₀ :=
  Finsupp.onFinset (available n) (fun d => MvPowerSeries.coeff d (part n f)) (supported n f)

theorem polynomialSlice_coe (n : ℕ) (f : S₀) :
    (polynomialSlice n f : S₀) = part n f := by
  apply MvPowerSeries.ext
  intro d
  exact (MvPolynomial.coeff_coe (polynomialSlice n f) d).trans rfl

/-- Explicit comparison to the accepted finite-kernel sourceWeight,
not a new homogeneous grading relation. -/
theorem polynomialSlice_grade (n : ℕ) (f : S₀) :
    ∀ d ∈ (polynomialSlice n f).support, SourceNormal.sourceWeight d = n := by
  intro d hd
  have hn := MvPolynomial.mem_support_iff.mp hd
  have hn' : MvPowerSeries.coeff d (part n f) ≠ 0 := by
    rw [← polynomialSlice_coe n f,MvPolynomial.coeff_coe]
    exact hn
  have hw := live_is_weight hn'
  rw [FiniteWeighted.source_weight_value] at hw
  exact hw

variable [CharZero K]

/-- Every weight slice is zero in the actual original quotient whenever
the full formal cover image is zero. No completion separation here. -/
theorem zero_quotient_slice (ι : K) (hi : ι^2 = -1) (f : S₀)
    (h : onCentral ι hi (Ideal.Quotient.mkₐ K (Ideal.span {(Surface.surf : S₀)}) f)=0)
    (n : ℕ) :
    Ideal.Quotient.mkₐ K (Ideal.span {(Surface.surf : S₀)}) (part n f)=0 := by
  change ambient ι f=0 at h
  have hz : onCentral ι hi (SourceNormal.readPoly (polynomialSlice n f))=0 := by
    change ambient ι (polynomialSlice n f : S₀)=0
    rw [polynomialSlice_coe,FiniteWeighted.ambient_component,h,map_zero]
  have hfinite := SourceNormal.homogeneous_source_kernel ι hi (polynomialSlice n f) n
    (polynomialSlice_grade n f) hz
  rw [← polynomialSlice_coe n f]
  exact hfinite

#print axioms polynomialSlice_coe
#print axioms polynomialSlice_grade
#print axioms zero_quotient_slice

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SourceFiniteSlice
end
