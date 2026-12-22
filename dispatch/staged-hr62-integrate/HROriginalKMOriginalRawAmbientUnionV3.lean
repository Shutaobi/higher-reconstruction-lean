import HROriginalKMOriginalRawAmbientRefinement
import HROriginalKMOpenIntersection

/-! True triple opens of the original raw projective ambient.  The
triple inverts precisely the union of the two changed residual slot
sets, together with the first coefficient exactly when either pair
needs it. The result is a native Scheme pullback of the literal legs. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientUnion

open W4Universal RawProjectiveMixedSwitch HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawAmbientRefinement
universe u
variable (K : Type u) [Field K]

local instance originalRawUnionWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

theorem originalRawAmbientResidual_primes (J : Finset (Fin 4))
    (x : PrimeSpectrum (FirstOriginalReciprocalRawFour K)) :
    x ∈ PrimeSpectrum.basicOpen (denominator (FirstUProduct K) J) ↔
      ∀ j ∈ J, x ∈ PrimeSpectrum.basicOpen (MvPolynomial.X j : FirstOriginalReciprocalRawFour K) := by
  change (x ∈ PrimeSpectrum.basicOpen (∏ j ∈ J, MvPolynomial.X j)) ↔ _
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.prod_insert hj, PrimeSpectrum.basicOpen_mul]
    change (x ∈ PrimeSpectrum.basicOpen (MvPolynomial.X j : FirstOriginalReciprocalRawFour K) ∧
      x ∈ PrimeSpectrum.basicOpen (∏ k ∈ J, MvPolynomial.X k)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h₁, h₂⟩ k hk
      rcases Finset.mem_insert.mp hk with rfl | hn
      · exact h₁
      · exact h₂ k hn
    · intro h
      exact ⟨h j (Finset.mem_insert_self _ _), fun k hk => h k (Finset.mem_insert_of_mem hk)⟩

private theorem rawAmbientUnion_first (e E : Bool) (p : Prop) :
    ((e || E) = true → p) ↔ (e = true → p) ∧ (E = true → p) := by
  cases e <;> cases E <;> simp

theorem rawAmbientUnion_range (J L : Finset (Fin 4)) (e E : Bool) :
    Set.range (rawAmbientExactIncl K (J ∪ L) (e || E)).base =
      Set.range (rawAmbientExactIncl K J e).base ∩ Set.range (rawAmbientExactIncl K L E).base := by
  ext x
  change x ∈ Set.range (rawAmbientExactIncl K (J ∪ L) (e || E)).base ↔
    x ∈ Set.range (rawAmbientExactIncl K J e).base ∧ x ∈ Set.range (rawAmbientExactIncl K L E).base
  let p : PrimeSpectrum (FirstOriginalReciprocalRawFour K) := x
  have u := rawAmbientExactIncl_mem K (J ∪ L) (e || E) p
  have l := rawAmbientExactIncl_mem K J e p
  have r := rawAmbientExactIncl_mem K L E p
  have du := originalRawAmbientResidual_primes K (J ∪ L) p
  have dl := originalRawAmbientResidual_primes K J p
  have dr := originalRawAmbientResidual_primes K L p
  have hf := rawAmbientUnion_first e E
    (p ∈ PrimeSpectrum.basicOpen (originalRawWholeFirstRatio K))
  constructor
  · intro h
    have hu := u.mp h
    have hslot := du.mp hu.1
    have hfirst := hf.mp hu.2
    exact ⟨l.mpr ⟨dl.mpr (fun j hj => hslot j (Finset.mem_union.mpr (Or.inl hj))), hfirst.1⟩,
      r.mpr ⟨dr.mpr (fun j hj => hslot j (Finset.mem_union.mpr (Or.inr hj))), hfirst.2⟩⟩
  · rintro ⟨hL, hR⟩
    have hl := l.mp hL
    have hr := r.mp hR
    refine u.mpr ⟨du.mpr ?_, hf.mpr ⟨hl.2, hr.2⟩⟩
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact dl.mp hl.1 j hj
    · exact dr.mp hr.1 j hj

theorem rawAmbientUnion_firstLeft (e E : Bool) : e = true → (e || E) = true := by
  intro h
  simp [h]

theorem rawAmbientUnion_firstRight (e E : Bool) : E = true → (e || E) = true := by
  intro h
  simp [h]

attribute [local instance] rawAmbientExactIncl_open

theorem rawAmbientUnion_pullback (J L : Finset (Fin 4)) (e E : Bool) :
    IsPullback
      (rawAmbientExactRefine K J (J ∪ L) Finset.subset_union_left e (e || E) (rawAmbientUnion_firstLeft e E))
      (rawAmbientExactRefine K L (J ∪ L) Finset.subset_union_right E (e || E) (rawAmbientUnion_firstRight e E))
      (rawAmbientExactIncl K J e) (rawAmbientExactIncl K L E) := by
  have hJ := rawAmbientExactRefine_reads K J (J ∪ L)
    Finset.subset_union_left e (e || E) (rawAmbientUnion_firstLeft e E)
  have hL := rawAmbientExactRefine_reads K L (J ∪ L)
    Finset.subset_union_right E (e || E) (rawAmbientUnion_firstRight e E)
  let f := rawAmbientExactRefine K J (J ∪ L) Finset.subset_union_left e (e || E) (rawAmbientUnion_firstLeft e E)
  have hf : f ≫ rawAmbientExactIncl K J e = rawAmbientExactIncl K (J ∪ L) (e || E) := hJ
  letI : IsOpenImmersion (f ≫ rawAmbientExactIncl K J e) :=
    hf.symm ▸ rawAmbientExactIncl_open K (J ∪ L) (e || E)
  refine Scheme.HROriginalKMOpenIntersection.isPullback_of_actual_range f _ _ _ (hf.trans hL.symm) ?_
  apply TopologicalSpace.Opens.ext
  change Set.range (f ≫ rawAmbientExactIncl K J e).base = _
  rw [hf]
  exact rawAmbientUnion_range K J L e E

#print axioms originalRawAmbientResidual_primes
#print axioms rawAmbientUnion_range
#print axioms rawAmbientUnion_pullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientUnion
