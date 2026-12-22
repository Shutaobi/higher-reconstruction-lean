import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroNaturality31

/-! An object isomorphic to the image of a specified zero-identity
object also has zero identity. The source and localized categories
are kept abstract here to avoid reducing a localization's implementation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w x y z zz
variable {k : Type u} [Field k] {S : Type w} {C : Type x} [CategoryTheory.Category.{y} C]
variable {D : Type z} [CategoryTheory.Category.{zz} D]

theorem originalHZero_literal_identZero_of_mappedObjectCover31 (L : Table.{u,v,w} k S)
    (Q : C ⥤ D) (G : D ⥤ OriginalHZeroObj31 L) (P : C → Prop)
    (hz : ∀ B : C, P B → L.ident (G.obj (Q.obj B)).val = 0)
    (X : D) (hx : ∃ B : C, P B ∧ Nonempty (Q.obj B ≅ X)) : L.ident (G.obj X).val = 0 := by
  obtain ⟨B,hB,⟨e⟩⟩ := hx
  exact originalHZero_literal_identZero_of_mapIso31 L G e (hz B hB)

#print axioms originalHZero_literal_identZero_of_mappedObjectCover31
end HigherReconstruction.PointRecovery.Morita.Table
end
