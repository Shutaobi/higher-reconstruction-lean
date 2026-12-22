import D5ActualSchemeAffineQCFullSubcategory
import D5ActualPublishedThreeAffineGeneration
import Mathlib.CategoryTheory.Functor.Const

/-! Chosen-object adapter for the checked three-map generation theorem.
The candidate degree-zero functors are defined on the actual QC source
category, not on all module sheaves. Only their values at the specified
sheaves are passed to the older transport proof. The actual derived
adjunction, reflection of isomorphisms and same-bundle isomorphism remain
explicit inputs. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedIndependentArc
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
universe u
variable {X Y : Scheme.{u}} {D E : Type*} [Category D] [Category E]

structure NativeActualQCDerivedAffineGenerationLink (g : Y ⟶ X)
    (F : NativeActualQCModules X ⥤ D) (F' : NativeActualQCModules Y ⥤ E)
    (S : ℤ → D ⥤ D) (S' : ℤ → E ⥤ E)
    (T : NativeActualQCModules X) (T' : NativeActualQCModules Y) where
  unit : NativeActualRelativeSectionUnit g T.obj T'.obj
  pull : D ⥤ E
  push : E ⥤ D
  adj : pull ⊣ push
  conservativity : push.ReflectsIsomorphisms
  shift : ∀ n, S' n ⋙ push ≅ push ⋙ S n
  samePullback : pull.obj (F.obj T) ≅ F'.obj T'

namespace NativeActualQCDerivedAffineGenerationLink
variable {g : Y ⟶ X} {F : NativeActualQCModules X ⥤ D} {F' : NativeActualQCModules Y ⥤ E}
  {S : ℤ → D ⥤ D} {S' : ℤ → E ⥤ E}
  {T : NativeActualQCModules X} {T' : NativeActualQCModules Y}

/-- Evaluation at the two chosen QC objects is all the older proof uses.
The constant functors here are only private evaluators for its parameters,
never an embedding of the category of all sheaves in a derived QC category. -/
private def atChosen (L : NativeActualQCDerivedAffineGenerationLink g F F' S S' T T') :
    NativeActualDerivedAffineGenerationLink g
      ((Functor.const X.Modules).obj (F.obj T)) ((Functor.const Y.Modules).obj (F'.obj T'))
      S S' T.obj T'.obj where
  unit := L.unit
  pull := L.pull
  push := L.push
  adj := L.adj
  conservativity := L.conservativity
  shift := L.shift
  samePullback := L.samePullback

theorem detects [HasZeroMorphisms E]
    (L : NativeActualQCDerivedAffineGenerationLink g F F' S S' T T')
    (origin : Detects S (F.obj T)) : Detects S' (F'.obj T') :=
  L.atChosen.detects origin

end NativeActualQCDerivedAffineGenerationLink

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedThreeAffineMaps_detect_same_QC_bundle_objects
    {D₀ D₁ D₂ D₃ : Type*} [Category D₀] [Category D₁] [Category D₂] [Category D₃]
    [HasZeroMorphisms D₁] [HasZeroMorphisms D₂] [HasZeroMorphisms D₃]
    {F₀ : NativeActualQCModules (independentOldRawScheme K) ⥤ D₀}
    {F₁ : NativeActualQCModules (publishedIndependentArc K c i hi) ⥤ D₁}
    {F₂ : NativeActualQCModules (publishedIndependentCompleted K c i hi) ⥤ D₂}
    {F₃ : NativeActualQCModules (publishedCompletedCentralSurface K c i hi) ⥤ D₃}
    {S₀ : ℤ → D₀ ⥤ D₀} {S₁ : ℤ → D₁ ⥤ D₁}
    {S₂ : ℤ → D₂ ⥤ D₂} {S₃ : ℤ → D₃ ⥤ D₃}
    {T₀ : NativeActualQCModules (independentOldRawScheme K)}
    {T₁ : NativeActualQCModules (publishedIndependentArc K c i hi)}
    {T₂ : NativeActualQCModules (publishedIndependentCompleted K c i hi)}
    {T₃ : NativeActualQCModules (publishedCompletedCentralSurface K c i hi)}
    (L₁ : NativeActualQCDerivedAffineGenerationLink (publishedIndependentArcToOld K c i hi)
      F₀ F₁ S₀ S₁ T₀ T₁)
    (L₂ : NativeActualQCDerivedAffineGenerationLink (publishedIndependentCompletedToArc K c i hi)
      F₁ F₂ S₁ S₂ T₁ T₂)
    (L₃ : NativeActualQCDerivedAffineGenerationLink (publishedCompletedCentralSurface_toGraph K c i hi)
      F₂ F₃ S₂ S₃ T₂ T₃)
    (old : Detects S₀ (F₀.obj T₀)) :
    Detects S₁ (F₁.obj T₁) ∧ Detects S₂ (F₂.obj T₂) ∧ Detects S₃ (F₃.obj T₃) :=
  nativeD5PublishedThreeAffineMaps_detect_same_bundles K c i hi
    L₁.atChosen L₂.atChosen L₃.atChosen old

#print axioms NativeActualQCDerivedAffineGenerationLink.detects
#print axioms nativeD5PublishedThreeAffineMaps_detect_same_QC_bundle_objects
end HigherReconstruction.D5ActualAffine
end
