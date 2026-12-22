import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroRetract31

/-! Push the same retract through any functor to the original H⁰
table before specializing the large native Fold functor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w x y
variable {k : Type u} [Field k] {S : Type w} {C : Type x} [CategoryTheory.Category.{y} C]

theorem originalHZero_literal_identZero_retractMap31 (L : Table.{u,v,w} k S)
    (G : C ⥤ OriginalHZeroObj31 L) {X Y : C} (i : X ⟶ Y) (p : Y ⟶ X)
    (hip : i ≫ p = 𝟙 X) (hY : L.ident (G.obj Y).val = 0) :
    L.ident (G.obj X).val = 0 := by
  have h : G.map i ≫ G.map p = 𝟙 (G.obj X) :=
    (G.map_comp i p).symm.trans ((congrArg (fun f : X ⟶ X => G.map f) hip).trans (G.map_id X))
  exact originalHZero_literal_identZero_retract31 L (G.map i) (G.map p) h hY

#print axioms originalHZero_literal_identZero_retractMap31
end HigherReconstruction.PointRecovery.Morita.Table
end
