import HigherReconstruction.D5GeoFiniteWeighted

/-! The actual hypersurface equation raises homogeneous weight by
exactly sixteen. The degree correction is taken inside the original
principal ideal, not in a hypothesized completed comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SurfaceWeight
open Chart (Axis Ring3)
open FiniteWeighted (sourceWeights)
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

local notation "S₀" => Ring3 K
local notation "F₀" => (Surface.surf : Ring3 K)
local notation "part" => MvPowerSeries.weightedHomogeneousComponent sourceWeights
local notation "Hom₀" => MvPowerSeries.IsWeightedHomogeneous sourceWeights

private theorem axis_grade (j : Axis) :
    Hom₀ (MvPowerSeries.X j : S₀) (sourceWeights j) := by
  intro e he
  change MvPowerSeries.coeff e (MvPowerSeries.monomial (Finsupp.single j 1) (1 : K)) ≠ 0 at he
  rw [MvPowerSeries.eq_of_coeff_monomial_ne_zero he,Finsupp.weight_single,one_smul]

/-- Homogeneity of the exact defining series X²+YZ²+Y⁴. -/
theorem surface_grade : Hom₀ F₀ 16 := by
  have hx : Hom₀ (MvPowerSeries.X Axis.x : S₀) 8 := by
    change Hom₀ (MvPowerSeries.X Axis.x : S₀) (sourceWeights Axis.x)
    exact axis_grade Axis.x
  have hy : Hom₀ (MvPowerSeries.X Axis.u : S₀) 4 := by
    change Hom₀ (MvPowerSeries.X Axis.u : S₀) (sourceWeights Axis.u)
    exact axis_grade Axis.u
  have hz : Hom₀ (MvPowerSeries.X Axis.z : S₀) 6 := by
    change Hom₀ (MvPowerSeries.X Axis.z : S₀) (sourceWeights Axis.z)
    exact axis_grade Axis.z
  have hx2 : Hom₀ ((MvPowerSeries.X Axis.x : S₀)^2) 16 := by
    change Hom₀ ((MvPowerSeries.X Axis.x : S₀)^2) (8+8)
    rw [pow_two]
    exact MvPowerSeries.IsWeightedHomogeneous.mul hx hx
  have hy2 : Hom₀ ((MvPowerSeries.X Axis.u : S₀)^2) 8 := by
    change Hom₀ ((MvPowerSeries.X Axis.u : S₀)^2) (4+4)
    rw [pow_two]
    exact MvPowerSeries.IsWeightedHomogeneous.mul hy hy
  have hz2 : Hom₀ ((MvPowerSeries.X Axis.z : S₀)^2) 12 := by
    change Hom₀ ((MvPowerSeries.X Axis.z : S₀)^2) (6+6)
    rw [pow_two]
    exact MvPowerSeries.IsWeightedHomogeneous.mul hz hz
  have hyz2 : Hom₀ ((MvPowerSeries.X Axis.u : S₀)*(MvPowerSeries.X Axis.z)^2) 16 := by
    change Hom₀ ((MvPowerSeries.X Axis.u : S₀)*(MvPowerSeries.X Axis.z)^2) (4+12)
    exact MvPowerSeries.IsWeightedHomogeneous.mul hy hz2
  have hy4 : Hom₀ ((MvPowerSeries.X Axis.u : S₀)^4) 16 := by
    change Hom₀ ((MvPowerSeries.X Axis.u : S₀)^(2+2)) (8+8)
    rw [pow_add]
    exact MvPowerSeries.IsWeightedHomogeneous.mul hy2 hy2
  change Hom₀ ((MvPowerSeries.X Axis.x : S₀)^2 +
    MvPowerSeries.X Axis.u*(MvPowerSeries.X Axis.z)^2 + (MvPowerSeries.X Axis.u)^4) 16
  exact MvPowerSeries.IsWeightedHomogeneous.add
    (MvPowerSeries.IsWeightedHomogeneous.add hx2 hyz2) hy4

/-- For all multiplier series, the actual surface equation shifts
the n-th multiplier component to the (16+n)-th product component. -/
theorem surface_mul_slice (f : S₀) (n : ℕ) :
    part (16+n) (F₀*f) = F₀ * part n f := by
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_weightedHomogeneousComponent]
  by_cases h : Finsupp.weight sourceWeights d=16+n
  · rw [if_pos h,MvPowerSeries.coeff_mul d F₀ f,MvPowerSeries.coeff_mul d F₀ (part n f)]
    apply Finset.sum_congr rfl
    intro v hv
    have hv₁ : v.1 + v.2 = d := Finset.mem_antidiagonal.mp hv
    have hsum : Finsupp.weight sourceWeights v.1 + Finsupp.weight sourceWeights v.2 = 16+n := by
      rw [← map_add,hv₁,h]
    by_cases he : Finsupp.weight sourceWeights v.1=16
    · have hv₂ : Finsupp.weight sourceWeights v.2=n := by omega
      rw [MvPowerSeries.coeff_weightedHomogeneousComponent,if_pos hv₂]
    · have hz := MvPowerSeries.IsWeightedHomogeneous.coeff_eq_zero (surface_grade (K:=K)) he
      simp only [hz,zero_mul]
  · rw [if_neg h]
    symm
    exact MvPowerSeries.IsWeightedHomogeneous.coeff_eq_zero
      (MvPowerSeries.IsWeightedHomogeneous.mul (surface_grade (K:=K))
        (MvPowerSeries.isWeightedHomogeneous_weightedHomogeneousComponent sourceWeights f n)) h

/-- An arbitrary multiple of the defining series has no component of
weight below sixteen. -/
theorem surface_mul_below (f : S₀) (n : ℕ) (hn : n < 16) :
    part n (F₀*f) = 0 := by
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_weightedHomogeneousComponent,map_zero]
  by_cases h : Finsupp.weight sourceWeights d=n
  · rw [if_pos h,MvPowerSeries.coeff_mul d F₀ f]
    apply Finset.sum_eq_zero
    intro v hv
    have hv₁ : v.1 + v.2 = d := Finset.mem_antidiagonal.mp hv
    have hsum : Finsupp.weight sourceWeights v.1 + Finsupp.weight sourceWeights v.2 = n := by
      rw [← map_add,hv₁,h]
    have he : Finsupp.weight sourceWeights v.1 ≠ 16 := by omega
    have hz := MvPowerSeries.IsWeightedHomogeneous.coeff_eq_zero (surface_grade (K:=K)) he
    rw [hz,zero_mul]
  · rw [if_neg h]

def quotientMap : S₀ →ₐ[K] Fibre.RingOf F₀ :=
  Ideal.Quotient.mkₐ K (Ideal.span {F₀})

/-- If two genuine source representatives have the same original
quotient class, the difference at weight 16+n has a multiplier of
weight n inside the literal surface ideal. -/
theorem quotient_difference_slice (f g : S₀) (h : quotientMap f=quotientMap g) (n : ℕ) :
    ∃ a : S₀, part (16+n) (f-g) = F₀ * part n a := by
  have hfg : f-g ∈ Ideal.span {(Surface.surf : Ring3 K)} := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change quotientMap (f-g)=0
    rw [map_sub,h,sub_self]
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hfg
  refine ⟨a,?_⟩
  rw [ha,surface_mul_slice]

#print axioms surface_grade
#print axioms surface_mul_slice
#print axioms surface_mul_below
#print axioms quotient_difference_slice

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SurfaceWeight
end
