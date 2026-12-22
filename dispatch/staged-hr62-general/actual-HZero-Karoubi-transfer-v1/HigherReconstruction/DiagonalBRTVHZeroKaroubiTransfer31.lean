import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import Mathlib.CategoryTheory.Equivalence

/-! Splitting degree-zero idempotents needs only the actual ordinary
H⁰ equivalence. Do not use a dg route to prove that the idempotent
completion step of a separately cited dg comparison adds no objects. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Karoubi
open CategoryTheory
universe u v w w'
variable {k : Type u} [Field k] {S : Type w} {T : Type w'}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,w'} k T}

theorem closed_of_originalHZeroEquiv31
    (E : OriginalHZeroObj31 L ≌ OriginalHZeroObj31 M) (h : closed L) :
    closed M := by
  intro x d hd
  let X : OriginalHZeroObj31 M := ⟨x⟩
  let f : X ⟶ X := d
  have hf : f ≫ f = f := hd
  let G := E.inverse
  let F := E.functor
  let Y := G.obj X
  let g : Y ⟶ Y := G.map f
  have hg : g ≫ g = g := by
    change G.map f ≫ G.map f = G.map f
    rw [← G.map_comp, hf]
  obtain ⟨z,i,p,hi,hp⟩ := h Y.val g hg
  let Z : OriginalHZeroObj31 L := ⟨z⟩
  let i₀ : Z ⟶ Y := i
  let p₀ : Y ⟶ Z := p
  have hi₀ : i₀ ≫ p₀ = 𝟙 Z := hi
  have hp₀ : p₀ ≫ i₀ = G.map f := hp
  let ε := E.counitIso.app X
  let i₁ : F.obj Z ⟶ X := F.map i₀ ≫ ε.hom
  let p₁ : X ⟶ F.obj Z := ε.inv ≫ F.map p₀
  have hnat : F.map (G.map f) ≫ ε.hom = ε.hom ≫ f :=
    E.counitIso.hom.naturality f
  refine ⟨(F.obj Z).val,i₁,p₁,?_,?_⟩
  · change (F.map i₀ ≫ ε.hom) ≫ (ε.inv ≫ F.map p₀) = 𝟙 (F.obj Z)
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp, hi₀, F.map_id]
  · change (ε.inv ≫ F.map p₀) ≫ (F.map i₀ ≫ ε.hom) = f
    calc
      _ = ε.inv ≫ ((F.map p₀ ≫ F.map i₀) ≫ ε.hom) := by
        simp only [Category.assoc]
      _ = ε.inv ≫ (F.map (G.map f) ≫ ε.hom) := by
        rw [← F.map_comp, hp₀]
      _ = f := by rw [hnat, Iso.inv_hom_id_assoc]

theorem closed_iff_originalHZeroEquiv31
    (E : OriginalHZeroObj31 L ≌ OriginalHZeroObj31 M) : closed L ↔ closed M :=
  ⟨closed_of_originalHZeroEquiv31 E,closed_of_originalHZeroEquiv31 E.symm⟩

#print axioms closed_of_originalHZeroEquiv31
#print axioms closed_iff_originalHZeroEquiv31
end HigherReconstruction.PointRecovery.Morita.Table.Karoubi
end
