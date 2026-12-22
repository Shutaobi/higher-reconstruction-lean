import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroNaturality31

/-! Use a genuine source object isomorphism followed by a genuine
natural factorization. This makes the comparison in the same literal
H⁰ without reducing the internal chosen localizations at use. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w x y z zz
variable {k : Type u} [Field k] {L : Type w} {C : Type x} {D : Type z}
variable [CategoryTheory.Category.{y} C] [CategoryTheory.Category.{zz} D]

theorem originalHZero_literal_identZero_of_mappedIsoAndNatIso31
    (T : Table.{u,v,w} k L) (U : C ⥤ D) (G : D ⥤ OriginalHZeroObj31 T)
    (S : C ⥤ OriginalHZeroObj31 T) (η : U ⋙ G ≅ S) (X : C) (Y : D)
    (e : U.obj X ≅ Y) (hY : T.ident (G.obj Y).val = 0) : T.ident (S.obj X).val = 0 := by
  have hx : T.ident ((U ⋙ G).obj X).val = 0 :=
    originalHZero_literal_identZero_of_mapIso31 T G e.symm hY
  exact originalHZero_literal_identZero_of_natIsoApp31 T η.symm X hx

#print axioms originalHZero_literal_identZero_of_mappedIsoAndNatIso31
end HigherReconstruction.PointRecovery.Morita.Table
end
