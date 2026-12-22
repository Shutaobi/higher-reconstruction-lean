import HigherReconstruction.D5ActualSameTStructureHeartSecondEpi
import D5ActualSameHeartConjugatedSelfExtensionTriangle
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! A section of the literal ordinary quotient q, given the actual
derived triangle of its ordinary arrows and comparisons into one
t-heart. This constructs neither the ordinary degree-zero realization
nor the selected projective object or its geometric comparisons. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe u v u' v' u'' v''

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
variable [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {H : Type u'} [Category.{v'} H] {A : Type u''} [Category.{v''} A]

theorem sameOrdinaryQuotient_hasSection_of_heart_projective
    (I : A ⥤ C) (hI : I.FullyFaithful)
    (t : TStructure C) (J : H ⥤ C) (hJ : J.FullyFaithful)
    (bounds : ∀ Z : H, t.le 0 (J.obj Z) ∧ t.ge 0 (J.obj Z))
    {P N : H} (hP : Projective P) {U M : A}
    (a : J.obj P ≅ I.obj U) (b : J.obj N ≅ I.obj M)
    (i : U ⟶ M) (q : M ⟶ U)
    (d : I.obj U ⟶ (I.obj U)⟦(1 : ℤ)⟧)
    (original : Triangle.mk (I.map i) (I.map q) d ∈ distTriang C) :
    ∃ s : U ⟶ M, s ≫ q = 𝟙 U := by
  obtain ⟨iH, qH, _hi, hq, hd⟩ :=
    sameHeart_conjugated_self_extension_triangle J hJ a b (I.map i) (I.map q) d original
  letI : Epi qH := epi_of_same_t_heart_triangle_second t J hJ bounds iH qH
    (a.hom ≫ d ≫ (shiftFunctor C (1 : ℤ)).map a.inv) hd
  letI : Projective P := hP
  let sH : P ⟶ N := Projective.factorThru (𝟙 P) qH
  have hsH : sH ≫ qH = 𝟙 P := Projective.factorThru_comp _ _
  let s : U ⟶ M := hI.preimage (a.inv ≫ J.map sH ≫ b.hom)
  have hs : I.map s = a.inv ≫ J.map sH ≫ b.hom := hI.map_preimage _
  have hqread : b.hom ≫ I.map q = J.map qH ≫ a.hom := by
    rw [hq]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨s, hI.map_injective ?_⟩
  calc
    I.map (s ≫ q) = (a.inv ≫ J.map sH ≫ b.hom) ≫ I.map q := by
      rw [Functor.map_comp, hs]
    _ = a.inv ≫ J.map sH ≫ (b.hom ≫ I.map q) := by simp only [Category.assoc]
    _ = a.inv ≫ J.map sH ≫ (J.map qH ≫ a.hom) := by rw [hqread]
    _ = a.inv ≫ J.map (sH ≫ qH) ≫ a.hom := by simp only [Functor.map_comp, Category.assoc]
    _ = I.map (𝟙 U) := by
      rw [hsH, J.map_id, I.map_id, Category.id_comp, Iso.inv_hom_id]

#print axioms sameOrdinaryQuotient_hasSection_of_heart_projective
end HigherReconstruction.D5ActualAffine
end
