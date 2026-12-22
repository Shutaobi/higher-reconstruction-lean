import HROriginalKMOriginalResidualOffSection
import HROriginalKMSecondPivotUnion

/-! The actual original factor intervals read all their included
linear factors, on every prime and after arbitrary pullback, not
just on K-points. The off-pivot denominator intentionally leaves
the selected middle factor uninverted. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffFactors

open W4Universal HROriginalResidualOffRecover HROriginalResidualOffSection
universe u v
variable (K : Type u) [Field K]

theorem offPrefix_prod (r : Fin 5) :
    prefixAt K r = ∏ k : Fin 5, if k < r then ell K k else 1 := by
  simp only [Fin.prod_univ_five]
  rfl

theorem offSuffix_prod (r : Fin 5) :
    suffixAt K r = ∏ k : Fin 5, if r < k then ell K k else 1 := by
  simp only [Fin.prod_univ_five]
  rfl

theorem offBetween_prod (j r : Fin 5) :
    strictBetween K j r = ∏ k : Fin 5, if j < k ∧ k < r then ell K k else 1 := by
  simp only [Fin.prod_univ_five]
  rfl

theorem offRightInterval_prod (r j : Fin 5) :
    rightInterval K r j = ∏ k : Fin 5, if r < k ∧ k ≤ j then ell K k else 1 := by
  simp only [Fin.prod_univ_five]
  rfl

private theorem primeOpenFiniteProduct {A : Type u} {ι : Type v} [CommRing A] (p : PrimeSpectrum A)
    (f : ι → A) (J : Finset ι) :
    p ∈ PrimeSpectrum.basicOpen (∏ k ∈ J, f k) ↔ ∀ k ∈ J, p ∈ PrimeSpectrum.basicOpen (f k) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.prod_insert hj, PrimeSpectrum.basicOpen_mul]
    change (p ∈ PrimeSpectrum.basicOpen (f j) ∧ p ∈ PrimeSpectrum.basicOpen (∏ k ∈ J, f k)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h₁, h₂⟩ k hk
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact h₁
      · exact h₂ k h
    · intro h
      exact ⟨h j (Finset.mem_insert_self _ _), fun k hk => h k (Finset.mem_insert_of_mem hk)⟩

theorem offConditionalProduct_outside {A : Type u} [CommRing A] (p : PrimeSpectrum A)
    (f : Cartan K →+* A) (keep : Fin 5 → Prop) [DecidablePred keep] :
    f (∏ k : Fin 5, if keep k then ell K k else 1) ∉ p.asIdeal ↔
      ∀ k, keep k → f (ell K k) ∉ p.asIdeal := by
  rw [map_prod]
  change p ∈ PrimeSpectrum.basicOpen (∏ k ∈ Finset.univ, f (if keep k then ell K k else 1)) ↔ _
  refine (primeOpenFiniteProduct p (fun k : Fin 5 => f (if keep k then ell K k else 1))
    (Finset.univ : Finset (Fin 5))).trans ?_
  constructor
  · intro h j hj
    have he := h j (Finset.mem_univ j)
    simpa only [if_pos hj] using he
  · intro h j _
    by_cases hj : keep j
    · simpa only [if_pos hj] using h j hj
    · rw [if_neg hj, map_one]
      simp

theorem offOtherDen_excludes_factors {A : Type u} [CommRing A] (p : PrimeSpectrum A)
    (f : OldVChart K →+* A) (r : Fin 5)
    (hout : f (offPivotOtherDen K r) ∉ p.asIdeal) (k : Fin 5) (hk : k ≠ r) :
    f (oldVCoeff K (ell K k)) ∉ p.asIdeal := by
  by_cases hkr : k < r
  · have hp : (f.comp (oldVCoeff K)) (prefixAt K r) ∉ p.asIdeal := by
      intro hv
      apply hout
      rw [offPivotOtherDen, map_mul, offPivotAlpha, map_neg, map_mul]
      exact p.asIdeal.mul_mem_right _ (p.asIdeal.neg_mem (p.asIdeal.mul_mem_left _ hv))
    have he := (offConditionalProduct_outside K p (f.comp (oldVCoeff K)) (fun j => j < r)).mp
      (by simpa only [← offPrefix_prod K r] using hp) k hkr
    exact he
  · have hrk : r < k := by omega
    have hs : (f.comp (oldVCoeff K)) (suffixAt K r) ∉ p.asIdeal := by
      intro hv
      apply hout
      rw [offPivotOtherDen, map_mul]
      exact p.asIdeal.mul_mem_left _ hv
    have he := (offConditionalProduct_outside K p (f.comp (oldVCoeff K)) (fun j => r < j)).mp
      (by simpa only [← offSuffix_prod K r] using hs) k hrk
    exact he

#print axioms offPrefix_prod
#print axioms offSuffix_prod
#print axioms offBetween_prod
#print axioms offRightInterval_prod
#print axioms offConditionalProduct_outside
#print axioms offOtherDen_excludes_factors

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffFactors
