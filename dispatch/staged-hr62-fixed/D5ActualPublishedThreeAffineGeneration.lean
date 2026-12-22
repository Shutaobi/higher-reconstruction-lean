import D5ActualRelativeSectionUnit
import D5ActualPublishedCompletedCentralSurface
import HROriginalKMPublishedIndependentCompleted
import HigherReconstruction.D5GeoGenerator

/-! Transport the generation of the one selected original bundle
through the three genuine affine maps in the independent published
diagram. Each external derived package is attached to its actual
Scheme map, original section unit, and canonical same bundle
comparison. Positive Ext vanishing is a different checked statement. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedIndependentArc
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
universe u
variable {X Y : Scheme.{u}} {D E : Type*} [Category D] [Category E]

structure NativeActualDerivedAffineGenerationLink (g : Y ⟶ X)
    (h : X.Modules ⥤ D) (h' : Y.Modules ⥤ E)
    (S : ℤ → D ⥤ D) (S' : ℤ → E ⥤ E) (T : X.Modules) (T' : Y.Modules) where
  unit : NativeActualRelativeSectionUnit g T T'
  pull : D ⥤ E
  push : E ⥤ D
  adj : pull ⊣ push
  conservativity : push.ReflectsIsomorphisms
  shift : ∀ n, S' n ⋙ push ≅ push ⋙ S n
  samePullback : pull.obj (h.obj T) ≅ h'.obj T'

theorem NativeActualDerivedAffineGenerationLink.detects
    {g : Y ⟶ X} {h : X.Modules ⥤ D} {h' : Y.Modules ⥤ E}
    {S : ℤ → D ⥤ D} {S' : ℤ → E ⥤ E} {T : X.Modules} {T' : Y.Modules}
    [HasZeroMorphisms E] (L : NativeActualDerivedAffineGenerationLink g h h' S S' T T')
    (origin : Detects S (h.obj T)) :
    Detects S' (h'.obj T') := by
  letI : L.push.ReflectsIsomorphisms := L.conservativity
  have gen := Generation.pull L.adj L.shift origin
  let e := L.samePullback
  intro x hx
  apply gen x
  intro n
  letI := hx n
  refine ⟨fun a b => ?_⟩
  have hab : e.inv ≫ a = e.inv ≫ b := Subsingleton.elim _ _
  calc
    a = e.hom ≫ e.inv ≫ a := (Iso.hom_inv_id_assoc e a).symm
    _ = e.hom ≫ e.inv ≫ b := congrArg (fun k => e.hom ≫ k) hab
    _ = b := Iso.hom_inv_id_assoc e b

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedThreeAffineMaps_detect_same_bundles
    {D₀ D₁ D₂ D₃ : Type*} [Category D₀] [Category D₁] [Category D₂] [Category D₃]
    [HasZeroMorphisms D₁] [HasZeroMorphisms D₂] [HasZeroMorphisms D₃]
    {F₀ : (independentOldRawScheme K).Modules ⥤ D₀}
    {F₁ : (publishedIndependentArc K c i hi).Modules ⥤ D₁}
    {F₂ : (publishedIndependentCompleted K c i hi).Modules ⥤ D₂}
    {F₃ : (publishedCompletedCentralSurface K c i hi).Modules ⥤ D₃}
    {S₀ : ℤ → D₀ ⥤ D₀} {S₁ : ℤ → D₁ ⥤ D₁}
    {S₂ : ℤ → D₂ ⥤ D₂} {S₃ : ℤ → D₃ ⥤ D₃}
    {T₀ : (independentOldRawScheme K).Modules}
    {T₁ : (publishedIndependentArc K c i hi).Modules}
    {T₂ : (publishedIndependentCompleted K c i hi).Modules}
    {T₃ : (publishedCompletedCentralSurface K c i hi).Modules}
    (L₁ : NativeActualDerivedAffineGenerationLink (publishedIndependentArcToOld K c i hi) F₀ F₁ S₀ S₁ T₀ T₁)
    (L₂ : NativeActualDerivedAffineGenerationLink (publishedIndependentCompletedToArc K c i hi) F₁ F₂ S₁ S₂ T₁ T₂)
    (L₃ : NativeActualDerivedAffineGenerationLink (publishedCompletedCentralSurface_toGraph K c i hi) F₂ F₃ S₂ S₃ T₂ T₃)
    (old : Detects S₀ (F₀.obj T₀)) :
    Detects S₁ (F₁.obj T₁) ∧ Detects S₂ (F₂.obj T₂) ∧ Detects S₃ (F₃.obj T₃) :=
  let one := L₁.detects old
  let two := L₂.detects one
  ⟨one, two, L₃.detects two⟩

#print axioms NativeActualDerivedAffineGenerationLink.detects
#print axioms nativeD5PublishedThreeAffineMaps_detect_same_bundles
end HigherReconstruction.D5ActualAffine
end
