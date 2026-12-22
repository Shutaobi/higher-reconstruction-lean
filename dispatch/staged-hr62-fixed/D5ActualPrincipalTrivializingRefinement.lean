import D5ActualChartFreeRetractSubopen
import D5ActualAtlasChartPrincipalBasis
import Mathlib.Topology.Compactness.Compact

/-! A pointwise genuine local trivialization of the same T admits a
finite refinement by actual principal images of the same affine chart.
Compactness is on that chart's original spectrum, not a new scheme. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

structure NativeOriginalChartFinitePrincipalFrames
    {X : Scheme.{u}} {A : CommRingCat.{u}} (j : Spec A ⟶ X) [IsOpenImmersion j]
    (T : X.Modules) where
  chosen : Finset (PrimeSpectrum A)
  coeff : {y : PrimeSpectrum A // y ∈ chosen} → A
  rank : {y : PrimeSpectrum A // y ∈ chosen} → ℕ
  frame : ∀ i, NativeActualChartFreeRetract T (nativeActualChartBasicOpen j (coeff i)) (Fin (rank i))
  cover : j.opensRange ≤ ⨆ i, nativeActualChartBasicOpen j (coeff i)

theorem nativeOriginalChart_exists_finitePrincipalFrames
    {X : Scheme.{u}} {A : CommRingCat.{u}} (j : Spec A ⟶ X) [IsOpenImmersion j]
    (T : X.Modules)
    (pointTrivial : ∀ x : X, x ∈ j.opensRange →
      ∃ (V : X.Opens) (_ : V ≤ j.opensRange) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualChartFreeRetract T V (Fin n))) :
    Nonempty (NativeOriginalChartFinitePrincipalFrames j T) := by
  classical
  have around (y : PrimeSpectrum A) : ∃ (a : A) (n : ℕ),
      y ∈ PrimeSpectrum.basicOpen a ∧
        Nonempty (NativeActualChartFreeRetract T (nativeActualChartBasicOpen j a) (Fin n)) := by
    have onChart : j.base y ∈ j.opensRange := ⟨y, rfl⟩
    obtain ⟨V, hV, hyn, n, ⟨F⟩⟩ := pointTrivial (j.base y) onChart
    have covered := (nativeActualChart_coverByBasicBelow j V hV) hyn
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp covered
    have hy : y ∈ j ⁻¹ᵁ (nativeActualChartBasicOpen j i.val) := hi
    rw [nativeActualChartBasicOpen_preimage] at hy
    exact ⟨i.val, n, hy, ⟨F.onSubopen i.property⟩⟩
  choose a n hPoint hFrame using around
  let U (y : PrimeSpectrum A) : Set (PrimeSpectrum A) := PrimeSpectrum.basicOpen (a y)
  have op (y : PrimeSpectrum A) : IsOpen (U y) := PrimeSpectrum.isOpen_basicOpen
  have covers : (Set.univ : Set (PrimeSpectrum A)) ⊆ ⋃ y, U y := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, hPoint y⟩
  obtain ⟨s, hs⟩ := (isCompact_univ : IsCompact (Set.univ : Set (PrimeSpectrum A))).elim_finite_subcover U op covers
  refine ⟨⟨s, fun i => a i.val, fun i => n i.val, (fun i => (hFrame i.val).some), ?_⟩⟩
  intro x hx
  have hr : x ∈ Set.range j.base := hx
  obtain ⟨y, rfl⟩ := hr
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
  obtain ⟨zs, hyv⟩ := Set.mem_iUnion.mp hz
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨z, zs⟩, ⟨y, hyv, rfl⟩⟩

#print axioms nativeOriginalChart_exists_finitePrincipalFrames
end HigherReconstruction.D5ActualAffine
end
