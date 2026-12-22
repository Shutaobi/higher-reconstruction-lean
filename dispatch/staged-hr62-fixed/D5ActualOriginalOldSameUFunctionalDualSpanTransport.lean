import D5ActualOriginalOldSameUFunctionalTransportRead
import D5ActualTransportedFunctionalDualSpan

/-! Transport actual old-section dual generation to the original
chosen native bundle. Both original isomorphisms and the structure
mark are the ones already used by the ordinary bundle equivalence. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules} {r : ℕ}

local notation "T₀" => NativeD5NamedOldGraphInput.nativeChosenBundle
  (nativeD5IndependentOldActualGraphInput K) U

theorem nativeD5OriginalOldSameUTransportedProjection_dualSpan
    (W : (literalSixChartScheme K).Opens)
    (p : Fin r → (U ⟶ nativeStructureModule (independentOldRawScheme K)))
    (span : let V := nativeD5OriginalOldSameUOldWindow K W
      ∀ l : chartSections V U →ₗ[chartRing V] chartRing V,
        ∃ a : Fin r → chartRing V, ∀ x : chartSections V U,
          l x = ∑ i, a i * nativeActualFunctionalAt V (p i) x) :
    ∀ l : chartSections W T₀ →ₗ[chartRing W] chartRing W,
      ∃ a : Fin r → chartRing W, ∀ x : chartSections W T₀,
        l x = ∑ i, a i * nativeActualFunctionalAt W
          (nativeD5OriginalOldSameUTransportedProjection K (p i)) x := by
  let e₁ := (nativeD5IndependentOldActualGraphInput K).independentIso
  let e₂ := nativeToIndependentOldRawIso K
  let V := e₂.inv ⁻¹ᵁ W
  let p₁ (i : Fin r) := nativeActualFunctionalTransportAlongIso e₁ (p i)
  let p₂ (i : Fin r) := nativeActualFunctionalTransportAlongIso e₂ (p₁ i)
  have h₁ := nativeActualFunctionalTransportAlongIso_dualSpan e₁ V p span
  have h₂ := nativeActualFunctionalTransportAlongIso_dualSpan e₂ W p₁ h₁
  intro l
  obtain ⟨a, ha⟩ := h₂ l
  refine ⟨a, fun x => (ha x).trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg
    (fun f : T₀ ⟶ nativeStructureModule (literalSixChartScheme K) =>
      a i * nativeActualFunctionalAt W f x)
    (nativeD5OriginalOldSameUTransportedProjection_reads_two K (p i)).symm

#print axioms nativeD5OriginalOldSameUTransportedProjection_dualSpan
end HigherReconstruction.D5ActualAffine
end
