import HigherReconstruction.PaperJoins.Sec081ActualAffineDerivedCanonicalTarget81
import HigherReconstruction.PaperJoins.Sec081ActualDerivedQCSubcategory81
import HigherReconstruction.D5GeoTilting

/-! Preserve the chosen original Kar bundle and its unbounded Tilts witness
through the actual affine derived equivalence along the isomorphism of
the old schemes. The functor/shift and degree-zero comparison fields are
ordinary derived pullback facts, not a reassertion of generation on the
target. The unit is an isomorphism on the source bundle, as it is for a
scheme isomorphism. This also applies to any adjunction with that property. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
set_option autoImplicit false
universe u v w

theorem actualHomSubsingletonOfTwoIsos81 {D : Type v} [Category.{w} D]
    {X X' Y Y' : D} (a : X ≅ X') (b : Y ≅ Y')
    (h : Subsingleton (X ⟶ Y)) : Subsingleton (X' ⟶ Y') := by
  letI := h
  constructor
  intro f g
  have he : a.hom ≫ f ≫ b.inv = a.hom ≫ g ≫ b.inv := Subsingleton.elim _ _
  exact (cancel_mono b.inv).1 ((cancel_epi a.hom).1 he)

/-- Source unbounded detection descends by a conservative right adjoint;
the source bundle's adjunction unit supplies the self-Ext comparison. -/
theorem actualTiltsFromAffineAdjunctionAtOwnUnit81
    {C D : Type v} [Category.{w} C] [Category.{w} D] [HasZeroMorphisms D]
    {S : ℤ→C⥤C} {T : ℤ→D⥤D} {U : C} {V : D}
    {F : C⥤D} {G : D⥤C}
    (adj : F ⊣ G) (conservative : G.ReflectsIsomorphisms)
    (shift : ∀ n,T n ⋙ G ≅ G ⋙ S n)
    (unit : U ≅ G.obj (F.obj U))
    (same : F.obj U ≅ V) (tile : Tilts S U) :
    Tilts T V := by
  letI := conservative
  have gen : Detects T (F.obj U) := Generation.pull adj shift tile.1
  refine ⟨?_,?_⟩
  · intro X h
    exact gen X (fun n => actualHomSubsingletonOfTwoIsos81 same.symm (Iso.refl _) (h n))
  · intro n hn
    have src : Subsingleton (U ⟶ (S n).obj (G.obj (F.obj U))) :=
      actualHomSubsingletonOfTwoIsos81 (Iso.refl U) ((S n).mapIso unit) (tile.2 n hn)
    have reached : Subsingleton (F.obj U ⟶ (T n).obj (F.obj U)) :=
      (Generation.shifted adj shift U (F.obj U) n).mpr src
    exact actualHomSubsingletonOfTwoIsos81 same ((T n).mapIso same) reached

theorem nativeActualTiltsFromKarSourceAtCanonicalUnit81
    {X Y : Scheme.{u}} (g : X ⟶ Y)
    {D₀ D₁ : Type v} [Category.{w} D₀] [Category.{w} D₁] [HasZeroMorphisms D₁]
    (R₀ : NativeActualSchemeDerivedQCRead81 Y D₀)
    (R₁ : NativeActualSchemeDerivedQCRead81 X D₁)
    (U : NativeActualQCModules Y) (V : NativeActualQCModules X)
    (η : NativeActualRelativeSectionUnit g U.obj V.obj) (hη : η.IsCanonicalPullbackUnit)
    (P : NativeActualAffineDerivedOrdinaryRead81 g R₀.degree R₁.degree R₀.shift R₁.shift U)
    (unit : R₀.degree.obj U ≅ P.push.obj (P.pull.obj (R₀.degree.obj U)))
    (tilts : Tilts R₀.shift (R₀.degree.obj U)) :
    Tilts R₁.shift (R₁.degree.obj V) := by
  letI := R₁.qcZero
  let A := P.atCanonical V η hη
  exact actualTiltsFromAffineAdjunctionAtOwnUnit81 A.adj A.conservative A.shift unit A.same tilts

#print axioms actualHomSubsingletonOfTwoIsos81
#print axioms actualTiltsFromAffineAdjunctionAtOwnUnit81
#print axioms nativeActualTiltsFromKarSourceAtCanonicalUnit81
end HigherReconstruction.D5ActualAffine
end
