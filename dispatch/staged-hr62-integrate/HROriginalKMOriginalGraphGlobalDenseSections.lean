import HROriginalKMRawAllNativeGlue
import HROriginalKMGlobalSectionsCover

/-! The same fixed dense open of the actual original glued graph
detects all global structure sheaf sections, not merely points.
Use the literal dense-to-quotient maps on all 32 original charts. -/
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalGraphGlobalDenseSections

open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawWholeDenseAgreement HROriginalKMRawAllNativeGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalSixDenseLanding_appTop_injective : Function.Injective (originalSixDenseLanding K).appTop := by
  intro r s hrs
  let C : Scheme.OpenCover.{0} (literalSixChartScheme K) := actualRawFramesCoverSix K
  refine TopCat.Presheaf.section_ext (literalSixChartScheme K).sheaf ⊤ _ _ ?_
  intro x _
  obtain ⟨a, y, hy⟩ := C.exists_eq x
  subst x
  let j := C.f a
  let d := originalRawFrameDenseToClosure K a.1 a.2
  have hchart : j.appTop r = j.appTop s := by
    have hj : d ≫ j = originalSixDenseLanding K := actualRawFrameIntoSix_reads_dense K a.1 a.2
    apply originalRawFrameDenseToClosure_appTop_injective K a.1 a.2
    change (j.appTop ≫ d.appTop) r = (j.appTop ≫ d.appTop) s
    rw [← Scheme.comp_appTop, hj]
    exact hrs
  letI : IsOpenImmersion j := C.map_prop a
  letI : IsIso (j.stalkMap y) := LocallyRingedSpace.IsOpenImmersion.stalk_iso j.toLRSHom y
  have hi : Function.Injective (j.stalkMap y) :=
    (ConcreteCategory.bijective_of_isIso (C := CommRingCat) (j.stalkMap y)).1
  apply hi
  change j.stalkMap y ((literalSixChartScheme K).presheaf.germ ⊤ (j.base y) trivial r) =
    j.stalkMap y ((literalSixChartScheme K).presheaf.germ ⊤ (j.base y) trivial s)
  calc
    _ = (C.X a).presheaf.germ ⊤ y trivial (j.appTop r) := Scheme.stalkMap_germ_apply j ⊤ y trivial r
    _ = (C.X a).presheaf.germ ⊤ y trivial (j.appTop s) :=
      congrArg (fun z : Γ(C.X a, ⊤) => (C.X a).presheaf.germ ⊤ y trivial z) hchart
    _ = _ := (Scheme.stalkMap_germ_apply j ⊤ y trivial s).symm

#print axioms originalSixDenseLanding_appTop_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalGraphGlobalDenseSections
