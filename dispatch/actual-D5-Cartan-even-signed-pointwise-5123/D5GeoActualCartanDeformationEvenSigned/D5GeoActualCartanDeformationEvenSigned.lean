import D5GeoActualCartanDeformationSquaredPermutation
import D5GeoActualCartanFamilyMirrorProduct

/-! Pointwise separation for the literal type-D5 data. Matching
the squared roots gives signs. The orbit product fixes sign parity
if nonzero; at a zero coordinate change a sign without changing the
point. This is not a categorical or analytic quotient statement. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

theorem actualD5DeformationCoordinates_eq_even_signed_permutation {b c : Vec K}
    (h : actualD5DeformationCoordinates b = actualD5DeformationCoordinates c) :
    ∃ (p : Equiv.Perm Index) (ε : Vec K),
      (∀ i : Index, (ε i)^2 = 1) ∧ (∏ i : Index, ε i) = 1 ∧
        (∀ i : Index, c (p i) = ε i * b i) := by
  classical
  obtain ⟨p, hp⟩ := actualD5DeformationCoordinates_eq_squared_permutation h
  have hP := (actualD5DeformationCoordinates_eq_familyF_and_product h).2
  have hs (i : Index) : ∃ x : K, x^2 = 1 ∧ c (p i) = x * b i := by
    rcases (actualFamily_same_square_iff_reflection_sign (c (p i)) (b i)).mp (hp i) with hi | hi
    · exact ⟨1, by simp, by simpa using hi⟩
    · exact ⟨-1, by simp, by simpa using hi⟩
  choose ε hε he using hs
  let q := ∏ i : Index, ε i
  have hq : q^2 = 1 := by
    dsimp [q]
    rw [pow_two, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by simpa only [pow_two] using hε i
  have heP : orbitProduct c = q * orbitProduct b := by
    calc
      _ = ∏ i : Index, c (p i) := (p.bijective.prod_comp c).symm
      _ = ∏ i : Index, ε i * b i := Finset.prod_congr rfl (fun i _ => he i)
      _ = _ := Finset.prod_mul_distrib
  by_cases hzero : orbitProduct b = 0
  · change (∏ i : Index, b i) = 0 at hzero
    obtain ⟨j, hj, hz⟩ := Finset.prod_eq_zero_iff.mp hzero
    let κ (i : Index) : K := if i = j then q else 1
    have hk (i : Index) : (κ i)^2 = 1 := by
      by_cases hij : i = j
      · simpa [κ, hij] using hq
      · simp [κ, hij]
    have hek : (∏ i ∈ (Finset.univ : Finset Index).erase j, κ i) = 1 :=
      Finset.prod_eq_one fun i hi => if_neg (Finset.ne_of_mem_erase hi)
    have hkp : (∏ i : Index, κ i) = q := by
      rw [← Finset.mul_prod_erase _ κ hj, hek, mul_one]
      simp [κ]
    let η (i : Index) := κ i * ε i
    refine ⟨p, η, ?_, ?_, ?_⟩
    · intro i
      change (κ i * ε i)^2 = 1
      rw [mul_pow, hk i, hε i, one_mul]
    · change (∏ i : Index, κ i * ε i) = 1
      rw [Finset.prod_mul_distrib, hkp]
      simpa only [pow_two] using hq
    · intro i
      by_cases hi : i = j
      · subst i
        simp only [he j, hz, mul_zero]
      · simpa [η, κ, hi] using he i
  · have hq1 : q = 1 := by
      apply mul_right_cancel₀ hzero
      rw [← heP, one_mul, hP]
    exact ⟨p, ε, hε, hq1, he⟩

#print axioms actualD5DeformationCoordinates_eq_even_signed_permutation
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
