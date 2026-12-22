import HigherReconstruction.DiagonalBRTVNativeAdditiveFactorProjection21

/-! The universal factor read in the additive homomorphism type expected
by scalar-closed generator extensionality. Only abstract carriers are
used here; no native quotient, tensor class or chart is elaborated. -/
namespace HigherReconstruction.DiagonalClasses
universe u v w

theorem addMonoidHom_comp_apply_of_read21
    {U : Type u} {W : Type v} {V : Type w}
    [AddZeroClass U] [AddZeroClass W] [AddZeroClass V]
    (e : U ≃+ W) (ρ : W ≃+ V) {x : U} {y : W} (h : e x = y) :
    (ρ.toAddMonoidHom.comp e.toAddMonoidHom) x = ρ y := by
  have hproj : (ρ.toAddMonoidHom.comp e.toAddMonoidHom) x = (e.trans ρ) x := rfl
  exact hproj.trans (addEquiv_apply_of_factors_read21 (e.trans ρ) e ρ rfl h)

#print axioms addMonoidHom_comp_apply_of_read21
end HigherReconstruction.DiagonalClasses
