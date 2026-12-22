import D5ActualAtlasChartPrincipalBasis
import D5ActualAtlasFiniteIntersectionRingFace

/-! The denominators of a true finite same-chart principal cover
generate the unit ideal in the chart's actual Γ(O). The proof
uses the original open immersion and its structure-section iso. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {I : Type v}

theorem nativeActualChartPrincipalDenominators_span_top
    (j : Spec A ⟶ X) [IsOpenImmersion j] (a : I → A)
    (cover : j.opensRange ≤ ⨆ i, nativeActualChartBasicOpen j (a i)) :
    Ideal.span (Set.range (fun i => (nativeActualChartRingIso j).inv (a i))) = ⊤ := by
  have cov : (⨆ i, PrimeSpectrum.basicOpen (a i)) = ⊤ := by
    apply top_unique
    intro x _
    have x0 : j.base x ∈ j.opensRange := ⟨x, rfl⟩
    obtain ⟨i, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp (cover x0)
    have h' : x ∈ j ⁻¹ᵁ (nativeActualChartBasicOpen j (a i)) := hx
    rw [nativeActualChartBasicOpen_preimage] at h'
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, h'⟩
  have h : Ideal.span (Set.range a) = ⊤ := PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp cov
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let e : A ≃+* R := (nativeActualChartRingIso j).symm.commRingCatIsoToRingEquiv
  have hR := congrArg (Ideal.map e.toRingHom) h
  have same : (e.toRingHom '' Set.range a : Set R) =
      Set.range (fun i => (nativeActualChartRingIso j).inv (a i)) := by
    ext x
    constructor
    · rintro ⟨z, ⟨i, rfl⟩, hzi⟩
      exact ⟨i,hzi⟩
    · rintro ⟨i,hi⟩
      exact ⟨a i, ⟨i,rfl⟩, hi⟩
  rw [Ideal.map_span, Ideal.map_top, same] at hR
  exact hR

#print axioms nativeActualChartPrincipalDenominators_span_top
end HigherReconstruction.D5ActualAffine
end
