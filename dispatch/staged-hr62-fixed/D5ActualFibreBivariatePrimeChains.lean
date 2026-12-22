import D5ActualFibrePrimeChains
import D5ActualFibrePrimeBelowPrincipal
import D5ActualFibrePolynomialHorizontalPrime
import D5ActualFibrePolynomialVerticalPrime

/-! No prime chain of length three in the actual iterated polynomial
ring over a field. The mixed case uses the true extended generator,
not a height comparison across an arbitrary base map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u

theorem actualFibreBivariatePolynomial_no_three {F : Type u} [Field F]
    (P : Ideal (Polynomial (Polynomial F))) (hp : P.IsPrime) : ¬ Three ⊥ P := by
  rintro ⟨upper,hu,huP,mid,hm,hmu,low,_,_,hlm⟩
  let A := Polynomial F
  let c : A →+* Polynomial A := Polynomial.C
  let q := upper.comap c
  letI : IsPrincipalIdealRing A := actualFibreFieldPolynomial_isPrincipalIdealRing F
  have midNonzero : mid ≠ ⊥ := by
    intro eq
    exact (not_lt_of_ge bot_le) (eq ▸ hlm)
  have comp_le : mid.comap c ≤ q := Ideal.comap_mono hmu.le
  have qn : q ≠ ⊥ := by
    intro eq
    have mz : mid.comap c = ⊥ := le_antisymm (eq ▸ comp_le) bot_le
    exact midNonzero (actualPolynomial_horizontal_prime_eq_bot_of_lt hm hu mz eq hmu)
  letI : q.IsPrime := hu.comap c
  have qmax : q.IsMaximal := Ideal.IsPrime.to_maximal_ideal qn
  have upperEq : upper = q.map c :=
    actualPolynomial_vertical_prime_eq_map_of_lt qmax hu hp (show q ≤ upper.comap c from le_rfl) huP
  have midBaseZero : mid.comap c = ⊥ := by
    by_contra mz
    letI : (mid.comap c).IsPrime := hm.comap c
    have mc : (mid.comap c).IsMaximal := Ideal.IsPrime.to_maximal_ideal mz
    have mcq := mc.eq_of_le qmax.ne_top comp_le
    have hqmid : q.map c ≤ mid := Ideal.map_le_iff_le_comap.mpr mcq.symm.le
    exact (not_le_of_gt hmu) (upperEq.symm ▸ hqmid)
  obtain ⟨a,ha⟩ := IsPrincipalIdealRing.principal q
  have gen : q = Ideal.span ({a} : Set A) := ha
  have a0 : a ≠ 0 := by
    intro ez
    exact qn (by rw [gen, ez, Ideal.span_singleton_zero])
  have aQ : a ∈ q := gen.symm ▸ Ideal.mem_span_singleton_self a
  have aNonunit : ¬ IsUnit a := fun e => qmax.ne_top (q.eq_top_of_isUnit_mem aQ e)
  have caNonunit : ¬ IsUnit (c a) := by
    intro e
    exact aNonunit (by simpa [c] using e.map (Polynomial.evalRingHom (0 : A)))
  have upperSpan : upper = Ideal.span ({c a} : Set (Polynomial A)) := by
    rw [upperEq, gen, Ideal.map_span, Set.image_singleton]
  have avoid : c a ∉ mid := by
    intro mem
    have h : a ∈ mid.comap c := mem
    exact a0 (Ideal.mem_bot.mp (midBaseZero ▸ h))
  exact midNonzero (actualPrime_eq_bot_below_principal_avoiding_generator hm caNonunit
    (upperSpan ▸ hmu.le) avoid)

#print axioms actualFibreBivariatePolynomial_no_three
end HigherReconstruction.D5Contact.Formal.Geometry.Height
end
