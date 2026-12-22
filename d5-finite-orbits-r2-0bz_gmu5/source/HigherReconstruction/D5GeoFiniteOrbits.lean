import HigherReconstruction.D5GeoRotationSupport
import HigherReconstruction.D5GeoReflectionCoeff

/-! Disjoint finite support partition for the literal fixed polynomial.
This stops before evaluating any words in the D5 quotient generators or
making any assertion of completed invariant-ring comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.FiniteOrbits
open CovariantChart
open ReflectionCoeff (Index swapped swapped_false swapped_true swapped_twice fixed_pair_coeff)
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

private theorem polynomial_pair (p : MvPolynomial Bool K)
    (hs : reflection (p : CoverSeries K) = (p : CoverSeries K)) (d : Index) :
    p.coeff (swapped d) = p.coeff d * (-1:K)^(d false) := by
  simpa only [MvPolynomial.coeff_coe] using fixed_pair_coeff (p : CoverSeries K) hs d

private theorem swap_support (p : MvPolynomial Bool K)
    (hs : reflection (p : CoverSeries K) = (p : CoverSeries K)) (d : Index) :
    swapped d ∈ p.support ↔ d ∈ p.support := by
  rw [MvPolynomial.mem_support_iff,MvPolynomial.mem_support_iff,polynomial_pair p hs d]
  exact mul_ne_zero_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

private theorem swap_inj : Function.Injective swapped := by
  intro x y h
  simpa only [swapped_twice] using congrArg swapped h

private theorem lower_image (p : MvPolynomial Bool K)
    (hs : reflection (p : CoverSeries K) = (p : CoverSeries K)) :
    p.support.filter (fun d => d false < d true) =
      (p.support.filter (fun d => d true < d false)).image swapped := by
  ext d
  rw [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨hd,hl⟩
    refine ⟨swapped d,Finset.mem_filter.mpr ⟨(swap_support p hs d).2 hd,?_⟩,swapped_twice d⟩
    simpa only [swapped_false,swapped_true] using hl
  · rintro ⟨e,he,rfl⟩
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp he
    refine ⟨(swap_support p hs e).2 hm,?_⟩
    simpa only [swapped_false,swapped_true] using hl

private theorem sum_partition {M : Type*} [AddCommMonoid M] (s : Finset Index) (g : Index → M) :
    ∑ d ∈ s, g d =
      (∑ d ∈ s.filter (fun d => d false=d true), g d) +
      (∑ d ∈ s.filter (fun d => d true<d false), g d) +
      (∑ d ∈ s.filter (fun d => d false<d true), g d) := by
  let ne := s.filter (fun d => d false≠d true)
  have up : ne.filter (fun d => d true<d false) = s.filter (fun d => d true<d false) := by
    ext d
    simp only [ne,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm,_⟩,hlt⟩
      exact ⟨hm,hlt⟩
    · rintro ⟨hm,hlt⟩
      exact ⟨⟨hm,by omega⟩,hlt⟩
  have down : ne.filter (fun d => ¬ d true<d false) = s.filter (fun d => d false<d true) := by
    ext d
    simp only [ne,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm,hne⟩,hnlt⟩
      exact ⟨hm,by omega⟩
    · rintro ⟨hm,hlt⟩
      exact ⟨⟨hm,by omega⟩,by omega⟩
  have h₁ : (∑ d ∈ s.filter (fun d => d false=d true), g d) + (∑ d ∈ ne, g d) =
      ∑ d ∈ s, g d := Finset.sum_filter_add_sum_filter_not s (fun d => d false=d true) g
  have h₂ : (∑ d ∈ s.filter (fun d => d true<d false), g d) +
      (∑ d ∈ s.filter (fun d => d false<d true), g d) = ∑ d ∈ ne, g d := by
    rw [←up,←down]
    exact Finset.sum_filter_add_sum_filter_not ne (fun d => d true<d false) g
  rw [←h₁,←h₂,add_assoc]

/-- Each pair appears once, with the exact sign of the actual reflection. -/
theorem finite_partition (p : MvPolynomial Bool K)
    (hs : reflection (p : CoverSeries K)=(p : CoverSeries K)) :
    p =
      (∑ d ∈ p.support.filter (fun d => d false=d true),
        MvPolynomial.monomial d (p.coeff d)) +
      (∑ d ∈ p.support.filter (fun d => d true<d false),
        (MvPolynomial.monomial d (p.coeff d) +
          MvPolynomial.monomial (swapped d) (p.coeff d * (-1:K)^(d false)))) := by
  let g : Index → MvPolynomial Bool K := fun d => MvPolynomial.monomial d (p.coeff d)
  calc
    p = ∑ d ∈ p.support, g d := MvPolynomial.as_sum p
    _ = (∑ d ∈ p.support.filter (fun d => d false=d true), g d) +
        (∑ d ∈ p.support.filter (fun d => d true<d false), g d) +
        (∑ d ∈ p.support.filter (fun d => d false<d true), g d) := sum_partition p.support g
    _ = _ := by
      rw [lower_image p hs,Finset.sum_image swap_inj.injOn,add_assoc,←Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      change MvPolynomial.monomial d (p.coeff d) + MvPolynomial.monomial (swapped d) (p.coeff (swapped d)) =
        MvPolynomial.monomial d (p.coeff d) + MvPolynomial.monomial (swapped d) (p.coeff d * (-1:K)^(d false))
      rw [polynomial_pair p hs d]

variable [CharZero K]

private theorem diagonal_even (f : CoverSeries K) (hs : reflection f=f) (d : Index)
    (hd : MvPowerSeries.coeff d f ≠ 0) (diag : d false=d true) :
    ∃ m : ℕ, d false=2*m ∧ d true=2*m := by
  have hfix : swapped d=d := by
    ext j
    cases j <;> simp only [swapped_false,swapped_true,diag]
  have hp := fixed_pair_coeff f hs d
  rw [hfix] at hp
  have hn : (-1:K)^(d false)=1 :=
    mul_left_cancel₀ hd (by simpa only [mul_one] using hp.symm)
  let m := d false/2
  have order : d false=2*m ∨ d false=2*m+1 := by dsimp [m]; omega
  have he : d false=2*m := by
    rcases order with he | ho
    · exact he
    · rw [ho,pow_succ,pow_mul] at hn
      norm_num at hn
  exact ⟨m,he,diag.symm.trans he⟩

/-- Actual oriented representatives are even diagonal or (m+6n,m),
n>0, with the sign measured by the common exponent m. -/
theorem representative_shape (a b : K) (ha : a^2-a+1=0) (hb : b=a⁻¹)
    (f : CoverSeries K) (hr : rotation a b f=f) (hs : reflection f=f)
    (d : Index) (hd : MvPowerSeries.coeff d f ≠ 0) (orient : d true≤d false) :
    (∃ m : ℕ, d false=2*m ∧ d true=2*m) ∨
    (∃ m n : ℕ, 0<n ∧ d false=m+6*n ∧ d true=m ∧
      MvPowerSeries.coeff (swapped d) f = MvPowerSeries.coeff d f * (-1:K)^m) := by
  by_cases diag : d false=d true
  · exact Or.inl (diagonal_even f hs d hd diag)
  · have hc := (RotationSupport.fixed_support_of_inverse a b ha hb f).mp hr d hd
    have hm : Nat.ModEq 6 (d true) (d false) := hc.symm
    obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' orient).mp hm
    have ex : d false=d true+6*n := by omega
    have pos : 0<n := by omega
    refine Or.inr ⟨d true,n,pos,ex,rfl,?_⟩
    have hp := fixed_pair_coeff f hs d
    rw [ex,pow_add,pow_mul,show (-1:K)^6=1 by norm_num,one_pow,mul_one] at hp
    exact hp

#print axioms finite_partition
#print axioms representative_shape

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.FiniteOrbits
end
