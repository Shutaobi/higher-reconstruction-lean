import HigherReconstruction.HHSemiCells

/-!
# Left semi-free approximation, III: taking the fibre of the composite

Starting with P ⟶ S ⟶ X and F ⟶ X ⟶ Y, we form the fibre P' of
S ⟶ X ⟶ Y. The octahedron is Mathlib's TR4 for these very maps.
The first arrow of the resulting extension P ⟶ P' ⟶ F is retained:
composing it with the map P' ⟶ S gives the original map P ⟶ S.
-/
namespace HigherReconstruction.HHSemi
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Preadditive Category
noncomputable section
variable {R C : Type*} [Ring R] [Category C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] {Q : C} (ρ : R →+* (End Q)ᵐᵒᵖ)

variable [HasZeroObject C] [Pretriangulated C]


theorem desuspend {X Y Z : C} (m : X ⟶ Y)
    (g : Y⟦(1:ℤ)⟧ ⟶ Z⟦(1:ℤ)⟧)
    (h : Z⟦(1:ℤ)⟧ ⟶ X⟦(1:ℤ)⟧⟦(1:ℤ)⟧)
    (ht : Triangle.mk (m⟦(1:ℤ)⟧') g h ∈ distTriang C) :
    ∃ (d : Y ⟶ Z) (δ : Z ⟶ X⟦(1:ℤ)⟧), Triangle.mk m d δ ∈ distTriang C := by
  let t := Triangle.mk (m⟦(1:ℤ)⟧') g h
  let u := (shiftFunctor (Triangle C) (-1:ℤ)).obj t
  let a : X ≅ u.obj₁ := (shiftEquiv C (1:ℤ)).unitIso.app X
  let b : Y ≅ u.obj₂ := -((shiftEquiv C (1:ℤ)).unitIso.app Y)
  let c : Z ≅ u.obj₃ := (shiftEquiv C (1:ℤ)).unitIso.app Z
  let d := b.hom ≫ u.mor₂ ≫ c.inv
  let δ := c.hom ≫ u.mor₃ ≫ a.inv⟦(1:ℤ)⟧'
  refine ⟨d,δ,isomorphic_distinguished u (t.shift_distinguished ht (-1:ℤ)) _
    (Triangle.isoMk _ _ a b c ?_ ?_ ?_)⟩
  · change m ≫ (-((shiftEquiv C (1:ℤ)).unitIso.app Y).hom) =
      ((shiftEquiv C (1:ℤ)).unitIso.app X).hom ≫
        ((-1:ℤ).negOnePow • m⟦(1:ℤ)⟧'⟦(-1:ℤ)⟧')
    rw [Int.negOnePow_neg,Int.negOnePow_one,comp_neg]
    change _ = _ ≫ ((-1:ℤ) • _)
    rw [neg_one_smul, comp_neg]
    exact congrArg Neg.neg ((shiftEquiv C (1:ℤ)).unitIso.hom.naturality m)
  · change (b.hom ≫ u.mor₂ ≫ c.inv) ≫ c.hom = _
    rw [assoc,assoc,Iso.inv_hom_id,comp_id]
  · change (c.hom ≫ u.mor₃ ≫ a.inv⟦(1:ℤ)⟧') ≫ a.hom⟦(1:ℤ)⟧' = _
    rw [assoc,assoc,←Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id,comp_id]

variable [IsTriangulated C]

theorem extend_fibre {P S X F Y : C} {a : P ⟶ S} {b : S ⟶ X} {c : X ⟶ P⟦(1:ℤ)⟧}
    {f : F ⟶ X} {u : X ⟶ Y} {v : Y ⟶ F⟦(1:ℤ)⟧}
    (hs : Triangle.mk a b c ∈ distTriang C) (hf : Triangle.mk f u v ∈ distTriang C) :
    ∃ (P' : C) (a' : P' ⟶ S) (c' : Y ⟶ P'⟦(1:ℤ)⟧)
      (m : P ⟶ P') (d : P' ⟶ F) (δ : F ⟶ P⟦(1:ℤ)⟧),
      Triangle.mk a' (b ≫ u) c' ∈ distTriang C ∧
      Triangle.mk m d δ ∈ distTriang C ∧ m ≫ a' = a := by
  obtain ⟨P',a',c',ht⟩ := distinguished_cocone_triangle₁ (b ≫ u)
  have t₁ : Triangle.mk b c (-a⟦(1:ℤ)⟧') ∈ distTriang C := rot_of_distTriang _ hs
  have t₂ : Triangle.mk u v (-f⟦(1:ℤ)⟧') ∈ distTriang C := rot_of_distTriang _ hf
  have t₃ : Triangle.mk (b ≫ u) c' (-a'⟦(1:ℤ)⟧') ∈ distTriang C := rot_of_distTriang _ ht
  let oct := Triangulated.someOctahedron (show b ≫ u = b ≫ u from rfl) t₁ t₂ t₃
  let m : P ⟶ P' := (shiftFunctor C (1:ℤ)).preimage oct.m₁
  have hm : m⟦(1:ℤ)⟧' = oct.m₁ := (shiftFunctor C (1:ℤ)).map_preimage _
  have mem := oct.mem
  rw [← hm] at mem
  obtain ⟨d,δ,hd⟩ := desuspend m oct.m₃ _ mem
  refine ⟨P',a',c',m,d,δ,ht,hd,?_⟩
  apply (shiftFunctor C (1:ℤ)).map_injective
  rw [Functor.map_comp,hm]
  have h := oct.comm₂
  rw [comp_neg,neg_inj] at h
  exact h

end
end HigherReconstruction.HHSemi
