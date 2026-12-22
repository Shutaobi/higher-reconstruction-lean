import D5ActualSpecBasicEndGluedSheaf
import D5ActualSpecEndTopReadSeparated
import D5ActualSectionEndExistsLocalizedOpen
import D5ActualSectionEndNestedLocalizationNaturality
import D5NativeKMPrincipalScalarsLocalization

/-! Exact degree-zero affine comparison for the given sheaf. The only
remaining local hypothesis is that its own principal section maps are
the localizations; the original structure ring already has its checked
principal localization. No choice of a replacement for T or its End. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

def NativeSpecActualModuleLocalizations (A : CommRingCat.{u}) (T : (Spec A).Modules) : Prop :=
  ∀ a : A,
    let W : (Spec A).Opens := nativeSpecBasicOpen A a
    letI : Module (nativeSpecTopSections A) (chartSections W T) :=
      nativeActualSectionModule (⊤ : (Spec A).Opens) W le_top T
    IsLocalizedModule (Submonoid.powers (nativeSpecSectionValue A a))
      (show chartSections (⊤ : (Spec A).Opens) T →ₗ[nativeSpecTopSections A] chartSections W T from
        nativeActualSectionsRestriction (⊤ : (Spec A).Opens) W le_top T)

variable (A : CommRingCat.{u}) (T : (Spec A).Modules)
theorem nativeSpec_actualEnd_principalExtension
    (h : NativeSpecActualModuleLocalizations A T)
    (f : Module.End (chartRing (⊤ : (Spec A).Opens)) (chartSections (⊤ : (Spec A).Opens) T)) (a : A) :
    ∃! g : Module.End (chartRing (nativeSpecBasicOpen A a)) (chartSections (nativeSpecBasicOpen A a) T),
      ∀ x : chartSections (⊤ : (Spec A).Opens) T,
        g (nativeActualSectionsRestriction ⊤ (nativeSpecBasicOpen A a) le_top T x) =
          nativeActualSectionsRestriction ⊤ (nativeSpecBasicOpen A a) le_top T (f x) :=
  nativeActualSectionEnd_existsUnique_on_localizedOpen
    (⊤ : (Spec A).Opens) (nativeSpecBasicOpen A a) le_top T
    (Submonoid.powers (nativeSpecSectionValue A a)) (nativeSpecBasicSections_localizes A a) (h a) f

def nativeSpec_basicEndFamily_ofTop
    (h : NativeSpecActualModuleLocalizations A T)
    (f : Module.End (chartRing (⊤ : (Spec A).Opens)) (chartSections (⊤ : (Spec A).Opens) T)) : NativeSpecBasicEndFamily A T where
  on a := (nativeSpec_actualEnd_principalExtension A T h f a).exists.choose
  natural a b le x :=
    nativeActualSectionEnd_nestedLocalization_natural
      (⊤ : (Spec A).Opens) (nativeSpecBasicOpen A a) (nativeSpecBasicOpen A b) le_top le T
      (Submonoid.powers (nativeSpecSectionValue A a)) (nativeSpecBasicSections_localizes A a) (h a) f
      ((nativeSpec_actualEnd_principalExtension A T h f a).exists.choose)
      ((nativeSpec_actualEnd_principalExtension A T h f b).exists.choose)
      ((nativeSpec_actualEnd_principalExtension A T h f a).exists.choose_spec)
      ((nativeSpec_actualEnd_principalExtension A T h f b).exists.choose_spec) x

theorem nativeSpec_gluedEnd_reads_actualTop
    (h : NativeSpecActualModuleLocalizations A T)
    (f : Module.End (chartRing (⊤ : (Spec A).Opens)) (chartSections (⊤ : (Spec A).Opens) T)) :
    evalLinear (⊤ : (Spec A).Opens) T (nativeSpec_basicEndFamily_ofTop A T h f).gluedSheafEnd = f := by
  let g := (nativeSpec_basicEndFamily_ofTop A T h f).gluedSheafEnd
  apply LinearMap.ext
  intro x
  change evalLinear (⊤ : (Spec A).Opens) T g x = f x
  apply nativeSpec_actualSection_eq_of_basicBelow A T
  intro i
  let W := nativeSpecBasicOpen A i.val
  let r := nativeActualSectionsRestriction (⊤ : (Spec A).Opens) W i.property T
  change r (evalLinear (⊤ : (Spec A).Opens) T g x) = r (f x)
  calc
    _ = evalLinear W T g (r x) := (evalLinear_restrict ⊤ W i.property T g x).symm
    _ = (nativeSpec_basicEndFamily_ofTop A T h f).on i.val (r x) :=
      (nativeSpec_basicEndFamily_ofTop A T h f).gluedSheafEnd_reads_basic i.val (r x)
    _ = _ := (nativeSpec_actualEnd_principalExtension A T h f i.val).exists.choose_spec x

theorem nativeSpec_actualEnd_existsUnique_of_topSections
    (h : NativeSpecActualModuleLocalizations A T)
    (f : Module.End (chartRing (⊤ : (Spec A).Opens)) (chartSections (⊤ : (Spec A).Opens) T)) :
    ∃! g : T ⟶ T, evalLinear (⊤ : (Spec A).Opens) T g = f := by
  let g := (nativeSpec_basicEndFamily_ofTop A T h f).gluedSheafEnd
  have readG := nativeSpec_gluedEnd_reads_actualTop A T h f
  refine ⟨g, readG, ?_⟩
  intro other readOther
  exact nativeSpec_actualEnd_eq_of_topRead A T other g h (readOther.trans readG.symm)

#print axioms nativeSpec_actualEnd_principalExtension
#print axioms nativeSpec_basicEndFamily_ofTop
#print axioms nativeSpec_gluedEnd_reads_actualTop
#print axioms nativeSpec_actualEnd_existsUnique_of_topSections

end HigherReconstruction.D5ActualAffine
end
