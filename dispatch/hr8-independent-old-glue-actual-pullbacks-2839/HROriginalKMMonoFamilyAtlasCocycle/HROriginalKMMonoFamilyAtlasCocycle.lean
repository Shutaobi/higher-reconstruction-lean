import HROriginalKMMonoFamilyAtlasTriple

/-! The exact triple cocycle for the independent old intersection
presentation. The three literal chart maps jointly determine a
map into the triple. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMonoFamilyAtlas
universe u v
variable {I : Type v} {A : Scheme.{u}} (D : MonoFamilyAtlas I A)

attribute [local instance] MonoFamilyAtlas.left_open

theorem MonoFamilyAtlas.triple_hom_ext {W : Scheme.{u}} {a b c : I}
    {f g : W ⟶ D.Triple a b c}
    (h₀ : f ≫ D.readZero a b c = g ≫ D.readZero a b c)
    (h₁ : f ≫ D.readOne a b c = g ≫ D.readOne a b c)
    (h₂ : f ≫ D.readTwo a b c = g ≫ D.readTwo a b c) : f = g := by
  apply pullback.hom_ext
  · apply (D.pair a b).hom_ext
    · simpa only [MonoFamilyAtlas.readZero, Category.assoc] using h₀
    · simpa only [MonoFamilyAtlas.readOne, Category.assoc] using h₁
  · apply (D.pair a c).hom_ext
    · rw [Category.assoc, Category.assoc, D.readZero_snd, D.readZero_snd]
      exact h₀
    · simpa only [MonoFamilyAtlas.readTwo, Category.assoc] using h₂

theorem MonoFamilyAtlas.shiftTriple_cocycle (a b c : I) :
    D.shiftTriple a b c ≫ D.shiftTriple b c a ≫ D.shiftTriple c a b = 𝟙 _ := by
  apply D.triple_hom_ext <;>
    simp only [Category.assoc, Category.id_comp, D.shiftTriple_zero, D.shiftTriple_one, D.shiftTriple_two]

#print axioms MonoFamilyAtlas.triple_hom_ext
#print axioms MonoFamilyAtlas.shiftTriple_cocycle
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMonoFamilyAtlas
