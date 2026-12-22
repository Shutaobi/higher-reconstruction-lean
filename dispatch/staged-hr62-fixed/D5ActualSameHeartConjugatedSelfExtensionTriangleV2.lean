import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! Transport an already distinguished self-extension triangle to
the given fully faithful inclusion using the supplied endpoint and
middle comparisons. Both arrows and the connecting map use the same
endpoint comparison. No heart, geometric object or splitting is
constructed here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
variable [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {H : Type u'} [Category.{v'} H]

theorem sameHeart_conjugated_self_extension_triangle
    (J : H ⥤ C) (hJ : J.FullyFaithful)
    {A B : H} {X M : C} (a : J.obj A ≅ X) (b : J.obj B ≅ M)
    (i : X ⟶ M) (q : M ⟶ X) (d : X ⟶ X⟦(1 : ℤ)⟧)
    (original : Triangle.mk i q d ∈ distTriang C) :
    ∃ (iH : A ⟶ B) (qH : B ⟶ A),
      J.map iH = a.hom ≫ i ≫ b.inv ∧
      J.map qH = b.hom ≫ q ≫ a.inv ∧
      Triangle.mk (J.map iH) (J.map qH)
        (a.hom ≫ d ≫ (shiftFunctor C (1 : ℤ)).map a.inv) ∈ distTriang C := by
  let iH : A ⟶ B := hJ.preimage (a.hom ≫ i ≫ b.inv)
  let qH : B ⟶ A := hJ.preimage (b.hom ≫ q ≫ a.inv)
  let dH : J.obj A ⟶ (J.obj A)⟦(1 : ℤ)⟧ :=
    a.hom ≫ d ≫ (shiftFunctor C (1 : ℤ)).map a.inv
  have hi : J.map iH = a.hom ≫ i ≫ b.inv := hJ.map_preimage _
  have hq : J.map qH = b.hom ≫ q ≫ a.inv := hJ.map_preimage _
  refine ⟨iH, qH, hi, hq, ?_⟩
  change Triangle.mk (J.map iH) (J.map qH) dH ∈ distTriang C
  refine isomorphic_distinguished (Triangle.mk i q d) original _ ?_
  refine Triangle.isoMk _ _ a b a ?_ ?_ ?_
  · change J.map iH ≫ b.hom = a.hom ≫ i
    simp only [hi, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · change J.map qH ≫ a.hom = b.hom ≫ q
    simp only [hq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · change dH ≫ (shiftFunctor C (1 : ℤ)).map a.hom = a.hom ≫ d
    dsimp only [dH]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
    rw [(shiftFunctor C (1 : ℤ)).map_id X, Category.comp_id]

#print axioms sameHeart_conjugated_self_extension_triangle
end HigherReconstruction.D5ActualAffine
end
