import D5ActualChartEndLocalization
import HigherReconstruction.PeifferCentreLocalized

/-! The same local endomorphism restriction also localizes over the original
base denominator. Do not replace s by a different chart denominator. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
universe u

variable {R T D V V' : Type u} [CommRing R] [CommRing T] [Algebra R T]
  [CommRing D] [Algebra T D]
  [AddCommGroup V] [Module T V] [Module.Finite T V] [Module.Projective T V]
  [AddCommGroup V'] [Module D V']
  [Module T (Module.End D V')] [IsScalarTower T D (Module.End D V')]
  [Module R (Module.End T V)] [IsScalarTower R T (Module.End T V)]
  [Module R (Module.End D V')] [IsScalarTower R T (Module.End D V')]

theorem originalChartEndRestriction_localizedOverBase (s : R)
    [IsLocalization (Submonoid.powers (algebraMap R T s)) D]
    (e : D ⊗[T] V ≃ₗ[D] V')
    (res : Module.End T V →ₗ[T] Module.End D V')
    (readback : ∀ (f : Module.End T V) (v : V),
      res f (e ((1:D) ⊗ₜ[T] v)) = e ((1:D) ⊗ₜ[T] f v)) :
    IsLocalizedModule (Submonoid.powers s) (res.restrictScalars R) := by
  letI : IsLocalizedModule (Submonoid.powers (algebraMap R T s)) res :=
    originalChartEndRestriction_localized (Submonoid.powers (algebraMap R T s)) e res readback
  exact ResidueDual.Series.cofinal_localization s (algebraMap R T s) rfl res

#print axioms originalChartEndRestriction_localizedOverBase
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
