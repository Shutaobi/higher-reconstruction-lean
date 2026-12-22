import HigherReconstruction.D5GeoSpinorRecurrence

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorDegreeSum
open CovariantChart
open ReflectionCoeff (Index swapped swapped_false swapped_true swapped_twice)
open FiniteWeighted (coverWeights)
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
local notation "S₀" => CoverSeries K

private theorem polynomial_pair (p : MvPolynomial Bool K) (ell : K)
    (hs : reflection (p : S₀) = MvPowerSeries.C ell * (p : S₀)) (d : Index) :
    p.coeff (swapped d) = ell * p.coeff d * (-1 : K)^(d true) := by
  simpa only [MvPolynomial.coeff_coe] using SpinorReflection.paired_coeff ell (p : S₀) hs d

private theorem swap_support (p : MvPolynomial Bool K) (ell : K) (hn : ell ≠ 0)
    (hs : reflection (p : S₀) = MvPowerSeries.C ell * (p : S₀)) (d : Index) :
    swapped d ∈ p.support ↔ d ∈ p.support := by
  rw [MvPolynomial.mem_support_iff,MvPolynomial.mem_support_iff,polynomial_pair p ell hs d]
  rw [mul_ne_zero_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),mul_comm ell,
    mul_ne_zero_iff_right hn]

private theorem swap_inj : Function.Injective swapped := by
  intro x y h
  simpa only [swapped_twice] using congrArg swapped h

private theorem lower_image (p : MvPolynomial Bool K) (ell : K) (hn : ell ≠ 0)
    (hs : reflection (p : S₀) = MvPowerSeries.C ell * (p : S₀)) :
    p.support.filter (fun d => d false < d true) =
      (p.support.filter (fun d => d true < d false)).image swapped := by
  ext d
  rw [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hd,hl⟩
    refine ⟨swapped d,Finset.mem_filter.mpr ⟨(swap_support p ell hn hs d).2 hd,?_⟩,swapped_twice d⟩
    simpa only [swapped_false,swapped_true] using hl
  · rintro ⟨e,he,rfl⟩
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp he
    refine ⟨(swap_support p ell hn hs e).2 hm,?_⟩
    simpa only [swapped_false,swapped_true] using hl

private theorem cover_weight (d : Index) :
    Finsupp.weight coverWeights d = d false+d true := by
  have hd : d = Finsupp.single false (d false) + Finsupp.single true (d true) := by
    ext j
    cases j <;> simp
  conv_lhs => rw [hd]
  simp only [map_add,Finsupp.weight_single,coverWeights,Nat.nsmul_eq_mul,mul_one]

variable [CharZero K]

theorem paired_sum (p : MvPolynomial Bool K) (a b ell : K) (ab : a*b=1)
    (ha : a^2-a+1=0) (hn : ell ≠ 0)
    (hr : rotation a b (p : S₀) = -(p : S₀))
    (hs : reflection (p : S₀) = MvPowerSeries.C ell * (p : S₀)) :
    p = ∑ d ∈ p.support.filter (fun d => d true<d false),
      (MvPolynomial.monomial d (p.coeff d) +
        MvPolynomial.monomial (swapped d) (ell*p.coeff d*(-1 : K)^(d true))) := by
  let g : Index → MvPolynomial Bool K := fun d => MvPolynomial.monomial d (p.coeff d)
  have lower : p.support.filter (fun d => ¬ d true<d false) =
      p.support.filter (fun d => d false<d true) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd,hh⟩
      have ne : MvPowerSeries.coeff d (p : S₀) ≠ 0 := by
        rw [MvPolynomial.coeff_coe]
        exact MvPolynomial.mem_support_iff.mp hd
      have hm := (SpinorSupport.semi_support a b ab ha (p : S₀)).mp hr d ne
      exact ⟨hd,by omega⟩
    · rintro ⟨hd,hh⟩
      exact ⟨hd,by omega⟩
  calc
    p = ∑ d ∈ p.support, g d := MvPolynomial.as_sum p
    _ = (∑ d ∈ p.support.filter (fun d => d true<d false), g d) +
        (∑ d ∈ p.support.filter (fun d => d false<d true), g d) := by
      rw [←lower,Finset.sum_filter_add_sum_filter_not]
    _ = _ := by
      rw [lower_image p ell hn hs,Finset.sum_image swap_inj.injOn,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      change MvPolynomial.monomial d (p.coeff d) +
        MvPolynomial.monomial (swapped d) (p.coeff (swapped d)) = _
      rw [polynomial_pair p ell hs d]

theorem pair_degree (p : MvPolynomial Bool K) (a b ell : K) (ab : a*b=1)
    (ha : a^2-a+1=0) (N : ℕ)
    (hN : MvPowerSeries.IsWeightedHomogeneous coverWeights (p : S₀) N)
    (hr : rotation a b (p : S₀) = -(p : S₀))
    (hs : reflection (p : S₀) = MvPowerSeries.C ell * (p : S₀))
    (d : Index) (hd : d ∈ p.support.filter (fun d => d true<d false)) :
    ∃ n : ℕ, d false = d true+6*n+3 ∧ N = 2*d true+6*n+3 := by
  obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hd
  have hc : MvPowerSeries.coeff d (p : S₀) ≠ 0 := by
    rw [MvPolynomial.coeff_coe]
    exact MvPolynomial.mem_support_iff.mp hp
  obtain ⟨⟨n,hn⟩,_⟩ := SpinorReflection.strict_upper_pair a b ell ab ha (p : S₀) hr hs d hc hl.le
  have hw : Finsupp.weight coverWeights d = N := hN hc
  rw [cover_weight,hn] at hw
  exact ⟨n,hn,by omega⟩

#print axioms paired_sum
#print axioms pair_degree
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorDegreeSum
end
