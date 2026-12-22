import D5ActualRelativeSectionUnit

/-! Read the actual unit on a single Zariski face. No total
choice of tensor comparisons on nonaffine opens is needed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {T : X.Modules} {T' : Y.Modules}

theorem readRestriction (η : NativeActualRelativeSectionUnit g T T')
    {V W : X.Opens} (h : W ≤ V) (h' : g ⁻¹ᵁ W ≤ g ⁻¹ᵁ V)
    (x : chartSections V T) :
    η.nat.app (op W) (nativeActualSectionsRestriction V W h T x) =
      nativeActualSectionsRestriction (g ⁻¹ᵁ V) (g ⁻¹ᵁ W) h' T'
        (η.nat.app (op V) x) := by
  let f : op V ⟶ op W := (homOfLE h).op
  let G := (TopologicalSpace.Opens.map g.base).op
  have equal : G.map f = (homOfLE h').op := Subsingleton.elim _ _
  have read := congrArg
    (fun k : T.val.presheaf.obj (op V) ⟶ (nativeActualSectionsOnPreimages g T').obj (op W) => k x)
    (η.nat.naturality f)
  change η.nat.app (op W) (T.val.presheaf.map f x) =
    T'.val.presheaf.map (G.map f) (η.nat.app (op V) x) at read
  rw [equal] at read
  exact read

#print axioms readRestriction
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
