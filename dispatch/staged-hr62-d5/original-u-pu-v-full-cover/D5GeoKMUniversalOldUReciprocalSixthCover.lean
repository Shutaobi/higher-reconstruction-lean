import D5GeoKMUniversalSixthActualChart
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
The original first `u=1` K–M affine cut is covered by the reciprocal open
`D(V)` and the genuine sixth-chart base open `D(P_u)`. This is a statement
about every prime after any ring map from the literal old C_u, not just
points over the ground field. It does not assert that the subsequent
projective graph over the second open, or the global completed X_c, has
already been identified.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u v
variable (K : Type u) [Field K]
variable {R : Type v} [CommRing R]

/-- The actual product `∏ (1 + V b_i)` reads one modulo the actual `V`. -/
theorem oldUPu_map_eq_one_of_V_zero
    (f : OldUBase K →+* R) (hV : f (oldUV K) = 0) : f (oldUPu K) = 1 := by
  rw [oldUPu, map_prod]
  apply Finset.prod_eq_one
  intro j _
  simp only [oldULambda, map_add, map_one, map_mul, hV, mul_zero, add_zero]

/-- The old `u=1` copy of `V` and the actual `P_u` generate the unit ideal,
even after arbitrary pullback to an affine ring. -/
theorem oldU_original_V_Pu_unitIdeal (f : OldUChart K →+* R) :
    Ideal.span ({f (oldUCoeff K (oldUV K)), f (oldUCoeff K (oldUPu K))} : Set R) = ⊤ := by
  let V := f (oldUCoeff K (oldUV K))
  let Pu := f (oldUCoeff K (oldUPu K))
  let I := Ideal.span ({V, Pu} : Set R)
  change I = ⊤
  apply (Ideal.eq_top_iff_one I).mpr
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hv : q V = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (show V ∈ ({V, Pu} : Set R) by simp))
  have hp : q Pu = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (show Pu ∈ ({V, Pu} : Set R) by simp))
  have h1 : q Pu = 1 :=
    oldUPu_map_eq_one_of_V_zero K (q.comp (f.comp (oldUCoeff K))) hv
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_one q).trans (h1.symm.trans hp))

/-- The reciprocal and sixth-chart base opens jointly cover every point
of an arbitrary affine scheme over the actual old u cut. -/
theorem oldU_original_V_Pu_cover (f : OldUChart K →+* R) :
    PrimeSpectrum.basicOpen (f (oldUCoeff K (oldUV K))) ⊔
      PrimeSpectrum.basicOpen (f (oldUCoeff K (oldUPu K))) = ⊤ := by
  let V := f (oldUCoeff K (oldUV K))
  let Pu := f (oldUCoeff K (oldUPu K))
  apply top_unique
  intro x _
  change V ∉ x.asIdeal ∨ Pu ∉ x.asIdeal
  by_cases hv : V ∈ x.asIdeal
  · right
    intro hp
    have hs : ({V, Pu} : Set R) ⊆ (x.asIdeal : Set R) :=
      Set.insert_subset_iff.mpr ⟨hv, Set.singleton_subset_iff.mpr hp⟩
    have hi : Ideal.span ({V, Pu} : Set R) ≤ x.asIdeal := Ideal.span_le.mpr hs
    have ha : Ideal.span ({V, Pu} : Set R) = ⊤ := oldU_original_V_Pu_unitIdeal K f
    rw [ha] at hi
    exact x.isPrime.ne_top (top_le_iff.mp hi)
  · exact Or.inl hv

#print axioms oldUPu_map_eq_one_of_V_zero
#print axioms oldU_original_V_Pu_unitIdeal
#print axioms oldU_original_V_Pu_cover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
