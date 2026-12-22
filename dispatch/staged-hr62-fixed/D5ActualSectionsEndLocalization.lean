import D5ActualChartEndLocalization

/-! If restriction of the actual module sections is localization, its
tensor comparison is determined by that very restriction. Naturality of
endomorphisms on sections then gives the actual End-localization map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
universe u

variable {T D V V' : Type u} [CommRing T] [CommRing D] [Algebra T D]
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
    nativeSectionTensorComparison S resSection ((1:D) ⊗ₜ[T] v) = resSection v := by
  let j : V →ₗ[T] D ⊗[T] V := TensorProduct.mk T D V 1
  letI : IsLocalizedModule S j := by
    change IsLocalizedModule S (TensorProduct.mk T D V 1)
    infer_instance
  change IsLocalizedModule.linearEquiv S j resSection (j v) = resSection v
  exact IsLocalizedModule.linearEquiv_apply S j resSection v

variable [Module.Finite T V] [Module.Projective T V]
  [Module T (Module.End D V')] [IsScalarTower T D (Module.End D V')]

theorem originalChartEndRestriction_localizedFromSections
    (resEnd : Module.End T V →ₗ[T] Module.End D V')
    (naturality : ∀ (f : Module.End T V) (v : V),
      resEnd f (resSection v) = resSection (f v)) :
    IsLocalizedModule S resEnd := by
  apply originalChartEndRestriction_localized S (nativeSectionTensorComparison S resSection)
  intro f v
  rw [nativeSectionTensorComparison_one,nativeSectionTensorComparison_one]
  exact naturality f v

#print axioms nativeSectionTensorComparison_one
#print axioms originalChartEndRestriction_localizedFromSections
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
