import HROriginalKMOriginalResidualOffFactors
import HROriginalKMOriginalWireOffSupport

/-! Any actual old-v prime with at most one vanishing linear factor
is in one of the exact off-pivot opens. No claim about X′ or Y′
is used here and the omitted factor need not be a unit. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffSelect
open W4Universal HROriginalResidualOffRecover HROriginalResidualOffSection HROriginalResidualOffFactors
open HROriginalWireOffSupport
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {R : Type u} [CommRing R]

theorem residual_den_open_of_except (P : PrimeSpectrum R)
    (f : OldVChart K →+* R) (r : Fin 5)
    (h : ∀ k, k ≠ r → f (oldVCoeff K (ell K k)) ∉ P.asIdeal) :
    f (offPivotOtherDen K r) ∉ P.asIdeal := by
  let fr := f.comp (oldVCoeff K)
  have hpre : fr (prefixAt K r) ∉ P.asIdeal := by
    rw [offPrefix_prod]
    apply (offConditionalProduct_outside K P fr (fun k => k < r)).mpr
    intro k hk
    exact h k (ne_of_lt hk)
  have hsu : fr (suffixAt K r) ∉ P.asIdeal := by
    rw [offSuffix_prod]
    apply (offConditionalProduct_outside K P fr (fun k => r < k)).mpr
    intro k hk
    exact h k (ne_of_gt hk)
  let η : K →+* R := fr.comp MvPolynomial.C
  have h₂u : IsUnit (2 : R) := by
    have h₂ : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using h₂.map η
  have hα : -(2 * fr (prefixAt K r)) ∉ P.asIdeal := by
    intro hneg
    have hp := P.asIdeal.neg_mem hneg
    rw [neg_neg] at hp
    exact hpre ((P.isPrime.mem_or_mem hp).resolve_left (prime_avoids_unit P h₂u))
  intro hw
  rw [offPivotOtherDen, offPivotAlpha, map_mul, map_neg, map_mul, map_ofNat] at hw
  exact hsu ((P.isPrime.mem_or_mem hw).resolve_left hα)

theorem residual_two_factors_if_no_other_open (P : PrimeSpectrum R)
    (f : OldVChart K →+* R) (h : ∀ r : Fin 5, f (offPivotOtherDen K r) ∈ P.asIdeal) :
    ∃ j k : Fin 5, j ≠ k ∧ f (oldVCoeff K (ell K j)) ∈ P.asIdeal ∧
      f (oldVCoeff K (ell K k)) ∈ P.asIdeal := by
  classical
  by_cases he : ∃ j : Fin 5, f (oldVCoeff K (ell K j)) ∈ P.asIdeal
  · obtain ⟨j, hj⟩ := he
    by_contra hn
    have hrest (k : Fin 5) (hkj : k ≠ j) : f (oldVCoeff K (ell K k)) ∉ P.asIdeal :=
      fun hk => hn ⟨j, k, Ne.symm hkj, hj, hk⟩
    exact residual_den_open_of_except K P f j hrest (h j)
  · have hrest (k : Fin 5) (_ : k ≠ 0) : f (oldVCoeff K (ell K k)) ∉ P.asIdeal :=
      fun hk => he ⟨k, hk⟩
    exact (residual_den_open_of_except K P f 0 hrest (h 0)).elim

#print axioms residual_den_open_of_except
#print axioms residual_two_factors_if_no_other_open
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualOffSelect
