import D5ActualSchemeStalkPointProductEval

/-! The real neighborhood-colimit cocone reading one coordinate
of the point product. The induced additive map has its exact germ
formula, before any adjunction or injective conclusion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} {M : X.Modules} {I : NativeActualSchemeStalkModuleFamily X}

def nativeActualSchemeStalkPointProductEvalCocone
    (f : M ⟶ nativeActualSchemeStalkPointProductSheaf I) (x : X) :
    Cocone ((OpenNhds.inclusion (X := TopCat.of X) x).op ⋙ M.val.presheaf) where
  pt := AddCommGrpCat.of (I x)
  ι :=
    { app := fun W => AddCommGrpCat.ofHom (nativeActualSchemeStalkPointProductEval f W.unop.2)
      naturality := fun U V i => by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro z
        let j : V.unop.1 ⟶ U.unop.1 := (OpenNhds.inclusion (X := TopCat.of X) x).map i.unop
        exact nativeActualSchemeStalkPointProductEval_restrict f j V.unop.2 z }

def nativeActualSchemeStalkPointProductEvalAddMap
    (f : M ⟶ nativeActualSchemeStalkPointProductSheaf I) (x : X) :
    TopCat.Presheaf.stalk M.val.presheaf x ⟶ AddCommGrpCat.of (I x) :=
  colimit.desc _ (nativeActualSchemeStalkPointProductEvalCocone f x)

theorem nativeActualSchemeStalkPointProductEvalAddMap_germ
    (f : M ⟶ nativeActualSchemeStalkPointProductSheaf I) {V : X.Opens}
    {x : X} (hx : x ∈ V) (z : chartSections V M) :
    nativeActualSchemeStalkPointProductEvalAddMap f x (TopCat.Presheaf.germ M.val.presheaf V x hx z) =
      nativeActualSchemeStalkPointProductEval f hx z := by
  let W : OpenNhds (X := TopCat.of X) x := ⟨V, hx⟩
  let c := nativeActualSchemeStalkPointProductEvalCocone f x
  exact congrArg (fun k : M.val.presheaf.obj (op V) ⟶ AddCommGrpCat.of (I x) => k z)
    (colimit.ι_desc c (op W))

#print axioms nativeActualSchemeStalkPointProductEvalCocone
#print axioms nativeActualSchemeStalkPointProductEvalAddMap
#print axioms nativeActualSchemeStalkPointProductEvalAddMap_germ
end HigherReconstruction.D5ActualAffine
end
