import D5NativeKMSixthActualHomogeneousPairs

/-! The literal four K–M pairs generate the unit ideal on all of D(P_u),
not just the V-unit portion. The fourth pair has the explicit Bézout
identity H - (V λ₅)(V Ẑ / λ₅) = 1. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra

open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u
variable {K : Type u} [Field K]

abbrev NativeSixthPrincipalRing (c : K) (i : {z : K // z ^ 2 = -1}) :=
  Localization.Away (nativeUChartProduct c i)

def nativeSixthPrincipalRead (c : K) (i : {z : K // z ^ 2 = -1}) :
    nativeUChartRing c i →+* NativeSixthPrincipalRing c i := algebraMap _ _

private theorem nativeSixth_factorProduct_dvd (c : K) (i : {z : K // z ^ 2 = -1})
    (J : Finset (Fin 5)) :
    (∏ k ∈ J, nativeUChartFactor c i k) ∣ nativeUChartProduct c i := by
  refine ⟨∏ k ∈ Jᶜ, nativeUChartFactor c i k, ?_⟩
  exact (Finset.prod_mul_prod_compl J (nativeUChartFactor c i)).symm

theorem nativeSixth_tail_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    IsUnit (nativeSixthPrincipalRead c i
      (∏ k ∈ nativeSixthTailIndices j, nativeUChartFactor c i k)) :=
  IsLocalization.Away.isUnit_of_dvd (S := NativeSixthPrincipalRing c i)
    (nativeUChartProduct c i) (nativeSixth_factorProduct_dvd c i (nativeSixthTailIndices j))

theorem nativeSixth_factor_isUnit (c : K) (i : {z : K // z ^ 2 = -1}) (k : Fin 5) :
    IsUnit (nativeSixthPrincipalRead c i (nativeUChartFactor c i k)) := by
  have h := nativeSixth_factorProduct_dvd c i ({k} : Finset (Fin 5))
  rw [Finset.prod_singleton] at h
  exact IsLocalization.Away.isUnit_of_dvd (S := NativeSixthPrincipalRing c i)
    (nativeUChartProduct c i) h

theorem nativeSixth_pair_unimodular (c : K) (i : {z : K // z ^ 2 = -1}) (j : Fin 4) :
    ∃ a b : NativeSixthPrincipalRing c i,
      nativeSixthPrincipalRead c i (nativeSixthPairU c i j) * a +
        nativeSixthPrincipalRead c i (nativeSixthPairV c i j) * b = 1 := by
  by_cases hj : j.val = 3
  · let V₀ := nativeSixthPrincipalRead c i (nativeUChartRatio c i)
    let Z₀ := nativeSixthPrincipalRead c i (nativeUChartZ c i)
    obtain ⟨l, hl⟩ := nativeSixth_factor_isUnit c i 4
    let iL : NativeSixthPrincipalRing c i := ↑l⁻¹
    have hL : (l : NativeSixthPrincipalRing c i) * iL = 1 := Units.mul_inv l
    refine ⟨1, -(V₀ * Z₀ * iL), ?_⟩
    rw [nativeSixthPairU, if_pos hj, nativeSixthPairV, if_pos hj, nativeUChartH,
      map_add, map_one, map_mul, map_pow, ← hl, mul_one]
    change 1 + V₀ ^ 2 * Z₀ + (V₀ * (l : NativeSixthPrincipalRing c i)) *
        -(V₀ * Z₀ * iL) = 1
    calc
      _ = 1 + (V₀ ^ 2 * Z₀ - V₀ ^ 2 * Z₀ * ((l : NativeSixthPrincipalRing c i) * iL)) := by
        ring
      _ = _ := by rw [hL, mul_one, sub_self, add_zero]
  · obtain ⟨l, hl⟩ := nativeSixth_tail_isUnit c i j
    refine ⟨0, ↑l⁻¹, ?_⟩
    rw [mul_zero, zero_add, nativeSixthPairV, if_neg hj, ← hl]
    exact Units.mul_inv l

#print axioms nativeSixth_tail_isUnit
#print axioms nativeSixth_factor_isUnit
#print axioms nativeSixth_pair_unimodular

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
