import D5ActualMeetEndModuleSheafAffineEvalLinearEquiv
import D5ActualMeetEndModuleSheafEvaluationLocalizedRead
import D5ActualMeetEndAffineEvalEquivRestrictScalars
import D5ActualChartPrincipalCoverFiniteProjective

/-! Actual End-sheaf localization on two given affine opens, using
the same T and ring restriction. Finite projectivity is obtained
from the actual pointwise frames on the larger chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A B : CommRingCat.{u}}

theorem nativeActualMeetEndModuleSheaf_localizes_of_affinePair
    (j : Spec A ⟶ X) (k : Spec B ⟶ X) [IsOpenImmersion j] [IsOpenImmersion k]
    (h : k.opensRange ≤ j.opensRange) (T : X.Modules)
    (point : NativeActualTPointwiseSplit T j.opensRange)
    (S : Submonoid (X.presheaf.obj (op j.opensRange)))
    (ringLoc : NativeActualRingLocalizes j.opensRange k.opensRange h S)
    (modLoc : NativeActualModuleLocalizes j.opensRange k.opensRange h T S) :
    NativeActualModuleLocalizes j.opensRange k.opensRange h (nativeActualMeetEndModuleSheaf T) S := by
  let W := j.opensRange
  let V := k.opensRange
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let E := nativeActualMeetEndModuleSheaf T
  letI : Module R (chartSections V E) := nativeActualSectionModule W V h E
  letI : Module R (NativeActualEndOnOpen T V) := nativeActualEndOnOpenModule W V h T
  let res : chartSections W E →ₗ[R] chartSections V E := nativeActualSectionsRestriction W V h E
  let eW := nativeActualMeetEndModuleSheafAffineEvalLinearEquiv j T point
  let eV := nativeActualMeetEndEvalEquiv_restrictScalars W V h T
    (nativeActualMeetEndModuleSheafAffineEvalLinearEquiv k T (point.onSubopen h))
  have pr := nativeActualChart_finiteProjective_of_pointwiseActualFrames j T point
  let L := nativeActualFiniteProjectiveEndLocalization W V h T S ringLoc modLoc pr.1 pr.2
  letI : IsLocalizedModule S L.map := L.localizes
  letI : IsLocalizedModule S (L.map.comp eW.toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right S L.map eW
  have same : eV.symm.toLinearMap.comp (L.map.comp eW.toLinearMap) = res := by
    apply LinearMap.ext
    intro x
    apply eV.injective
    change eV (eV.symm (L.map (eW x))) = eV (res x)
    rw [eV.apply_symm_apply]
    exact nativeActualMeetEndModuleSheafEvaluation_localized_restriction h T S ringLoc modLoc L x
  change IsLocalizedModule S res
  rw [← same]
  exact IsLocalizedModule.of_linearEquiv S (L.map.comp eW.toLinearMap) eV.symm

#print axioms nativeActualMeetEndModuleSheaf_localizes_of_affinePair
end HigherReconstruction.D5ActualAffine
end
