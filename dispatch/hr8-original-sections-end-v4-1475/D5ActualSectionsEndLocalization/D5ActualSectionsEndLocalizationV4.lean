import D5ActualChartEndLocalization

/-! If restriction of the actual module sections is localization, its
tensor comparison is determined by that very restriction. Naturality of
endomorphisms on sections then gives the actual End-localization map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
universe u

variable {T D V V' : Type u} [CommRing T] [CommRing D] [algTD : Algebra T D]
  [AddCommGroup V] [Module T V]
  [AddCommGroup V'] [Module D V'] [Module T V'] [IsScalarTower T D V']
  (S : Submonoid T) [IsLocalization S D]
  (resSection : V →ₗ[T] V') [IsLocalizedModule S resSection]

def nativeSectionTensorComparison : D ⊗[T] V ≃ₗ[D] V' := by
  let j : V →ₗ[T] D ⊗[T] V := TensorProduct.mk T D V 1
  letI : IsLocalizedModule S j := by
    change IsLocalizedModule S (TensorProduct.mk T D V 1)
    infer_instance
  exact (IsLocalizedModule.linearEquiv S j resSection).extendScalarsOfIsLocalization S D

theorem nativeSectionTensorComparison_one (v : V) :
    nativeSectionTensorComparison (D:=D) S resSection ((1:D) ⊗ₜ[T] v) = resSection v := by
  let j : V →ₗ[T] D ⊗[T] V := TensorProduct.mk T D V 1
  letI : IsLocalizedModule S j := by
    change IsLocalizedModule S (TensorProduct.mk T D V 1)
    infer_instance
  change IsLocalizedModule.linearEquiv S j resSection (j v) = resSection v
  exact IsLocalizedModule.linearEquiv_apply S j resSection v

variable [finV : Module.Finite T V] [projV : Module.Projective T V]
  [endMod : Module T (Module.End D V')]

/-- Pin the T action on End to the actual linear-map input's module action,
not the separately inferred pointwise instance from the section module. -/
theorem originalChartEndRestriction_localizedFromSections
    [endTower : @IsScalarTower T D (Module.End D V') algTD.toSMul
      (inferInstance : SMul D (Module.End D V'))
      endMod.toDistribMulAction.toDistribSMul.toSMul]
    (resEnd : Module.End T V →ₗ[T] Module.End D V')
    (naturality : ∀ (f : Module.End T V) (v : V),
      resEnd f (resSection v) = resSection (f v)) :
    IsLocalizedModule S resEnd := by
  let e : D ⊗[T] V ≃ₗ[D] V' := nativeSectionTensorComparison (D:=D) S resSection
  have readback (f : Module.End T V) (v : V) :
      resEnd f (e ((1:D) ⊗ₜ[T] v)) = e ((1:D) ⊗ₜ[T] f v) := by
    change resEnd f (nativeSectionTensorComparison (D:=D) S resSection ((1:D) ⊗ₜ[T] v)) =
      nativeSectionTensorComparison (D:=D) S resSection ((1:D) ⊗ₜ[T] f v)
    simpa only [nativeSectionTensorComparison_one] using naturality f v
  exact @originalChartEndRestriction_localized T D V V' _ _ algTD _ _ finV projV _ _
    endMod endTower S _ e resEnd readback

#print axioms nativeSectionTensorComparison_one
#print axioms originalChartEndRestriction_localizedFromSections
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
