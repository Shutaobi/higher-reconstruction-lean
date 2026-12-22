import D5ActualChartModulePullbackEndRead

/-! The actual section pullback, if given by the natural unit map to
sections on inverse opens, commutes on every original face. The proof
uses naturality on the actual morphism of opens; no extra face square
on the End algebras is presumed. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

abbrev nativeActualSectionsOnPreimages (g : Y ⟶ X) (T' : Y.Modules) :
    X.Opensᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (TopologicalSpace.Opens.map g.base).op ⋙ T'.val.presheaf

theorem nativeActualPullbackSections_square_of_naturality
    (g : Y ⟶ X) (T : X.Modules) (T' : Y.Modules)
    (P : ∀ W : X.Opens, NativeActualChartModulePullback g W T T')
    (η : T.val.presheaf ⟶ nativeActualSectionsOnPreimages g T')
    (read : ∀ (W : X.Opens) (x : chartSections W T), η.app (op W) x = (P W).sections x)
    (U V : X.Opens) (h : V ≤ U) (h' : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U)
    (x : chartSections U T) :
    (P V).sections (nativeActualSectionsRestriction U V h T x) =
      nativeActualSectionsRestriction (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h' T' ((P U).sections x) := by
  let f : op U ⟶ op V := (homOfLE h).op
  let G := (TopologicalSpace.Opens.map g.base).op
  have face : G.map f = (homOfLE h').op := Subsingleton.elim _ _
  have n := congrArg
    (fun k : T.val.presheaf.obj (op U) ⟶ (nativeActualSectionsOnPreimages g T').obj (op V) => k x)
    (η.naturality f)
  change η.app (op V) ((T.val.presheaf.map f) x) =
    (T'.val.presheaf.map (G.map f)) (η.app (op U) x) at n
  rw [face, read V, read U] at n
  exact n

#print axioms nativeActualPullbackSections_square_of_naturality
end HigherReconstruction.D5ActualAffine
end
