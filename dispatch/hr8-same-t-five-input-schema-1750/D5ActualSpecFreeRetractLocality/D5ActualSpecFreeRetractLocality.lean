import D5ActualChartFreeRetractLocalization
import D5ActualSpecEndFromTopSections

/-! A genuine local split of the original restricted T is sufficient
for the already verified affine top-section comparison. Neither the
sheaf nor its natural principal restriction is replaced. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v

theorem nativeSpec_actualModuleLocalizations_of_freeRetract
    (A : CommRingCat.{u}) (T : (Spec A).Modules) {I : Type v} [Fintype I] [DecidableEq I]
    (P : NativeActualChartFreeRetract T (⊤ : (Spec A).Opens) I) :
    NativeSpecActualModuleLocalizations A T := by
  intro a
  exact nativeActualChartFreeRetract_localized P (nativeSpecBasicOpen A a) le_top
    (Submonoid.powers (nativeSpecSectionValue A a)) (nativeSpecBasicSections_localizes A a)

#print axioms nativeSpec_actualModuleLocalizations_of_freeRetract
end HigherReconstruction.D5ActualAffine
end
