import D5ActualSchemeStalkPointProductSheaf
import D5ActualAtlasSectionsRestriction

/-! Literal evaluation at x of a morphism into the actual point
product. Shrinking the neighborhood and the source section does
not change this coordinate. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {M : X.Modules} {I : NativeActualSchemeStalkModuleFamily X}

def nativeActualSchemeStalkPointProductEval
    (f : M ⟶ nativeActualSchemeStalkPointProductSheaf I) {V : X.Opens} {x : X}
    (hx : x ∈ V) : chartSections V M →+ I x where
  toFun z :=
    ((f.val.app (op V)).hom z :
      NativeActualSchemePointProductSections (nativeActualSchemeStalkPointGroups I) V) ⟨x, hx⟩
  map_zero' := congrArg
    (fun a : NativeActualSchemePointProductSections (nativeActualSchemeStalkPointGroups I) V =>
      a ⟨x, hx⟩) (f.val.app (op V)).hom.map_zero
  map_add' z w := congrArg
    (fun a : NativeActualSchemePointProductSections (nativeActualSchemeStalkPointGroups I) V =>
      a ⟨x, hx⟩) ((f.val.app (op V)).hom.map_add z w)

theorem nativeActualSchemeStalkPointProductEval_restrict
    (f : M ⟶ nativeActualSchemeStalkPointProductSheaf I) {U V : X.Opens}
    (i : V ⟶ U) {x : X} (hx : x ∈ V) (z : chartSections U M) :
    nativeActualSchemeStalkPointProductEval f hx (M.val.presheaf.map i.op z) =
      nativeActualSchemeStalkPointProductEval f (leOfHom i hx) z :=
  congrArg (fun w : NativeActualSchemePointProductSections (nativeActualSchemeStalkPointGroups I) V =>
    w ⟨x, hx⟩) (PresheafOfModules.naturality_apply f.val i.op z)

theorem nativeActualSchemeStalkPointProductEval_smul
    (f : M ⟶ nativeActualSchemeStalkPointProductSheaf I) {V : X.Opens}
    {x : X} (hx : x ∈ V) (r : chartRing V) (z : chartSections V M) :
    nativeActualSchemeStalkPointProductEval f hx (r • z) =
      (X.presheaf.germ V x hx).hom r • nativeActualSchemeStalkPointProductEval f hx z :=
  congrArg (fun w : NativeActualSchemePointProductSections (nativeActualSchemeStalkPointGroups I) V =>
    w ⟨x, hx⟩) ((f.val.app (op V)).hom.map_smul r z)

#print axioms nativeActualSchemeStalkPointProductEval
#print axioms nativeActualSchemeStalkPointProductEval_restrict
#print axioms nativeActualSchemeStalkPointProductEval_smul
end HigherReconstruction.D5ActualAffine
end
