import D5ActualSchemeModuleStalkModule
import D5ActualSchemeStalkPointProductEvalCocone

/-! The coordinate read of a morphism into the true point product
is stalk-ring-linear; the ring action is the same literal germ
action used to construct both the stalk module and the point product. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {M : X.Modules} {I : NativeActualSchemeStalkModuleFamily X}

local notation "SAct" => nativeActualSchemeModuleStalkScalarOperation
local notation "sRead" => nativeActualSchemeModuleStalkScalarOperation_reads

theorem nativeActualSchemeStalkPointProductEvalAddMap_smul
    (f : M ⟶ nativeActualSchemeStalkPointProductSheaf I) (x : X)
    (a : X.presheaf.stalk x) (z : TopCat.Presheaf.stalk M.val.presheaf x) :
    nativeActualSchemeStalkPointProductEvalAddMap f x (SAct M x a z) =
      a • nativeActualSchemeStalkPointProductEvalAddMap f x z := by
  obtain ⟨p⟩ := nativeActualSchemeStalkScalarRepresentative_exists M x a z
  let g := nativeActualSchemeStalkPointProductEvalAddMap f x
  let k := nativeActualSchemeStalkPointProductEval f p.mem
  let r := nativeActualSchemeRingGerm p.mem p.r
  let gM := nativeActualSchemeAdditiveGerm M p.mem
  have hz : k p.m = g z :=
    (nativeActualSchemeStalkPointProductEvalAddMap_germ f p.mem p.m).symm.trans
      (congrArg (fun t : TopCat.Presheaf.stalk M.val.presheaf x => g t) p.reads_m)
  calc
    _ = g (gM (p.r • p.m)) :=
      congrArg (fun t : TopCat.Presheaf.stalk M.val.presheaf x => g t)
        (sRead M p.mem p.reads_r p.reads_m)
    _ = k (p.r • p.m) := nativeActualSchemeStalkPointProductEvalAddMap_germ f p.mem (p.r • p.m)
    _ = r • k p.m := nativeActualSchemeStalkPointProductEval_smul f p.mem p.r p.m
    _ = _ := congrArg₂ (fun (a' : X.presheaf.stalk x) (b : I x) => a' • b) p.reads_r hz

def nativeActualSchemeStalkPointProductRead
    (f : M ⟶ nativeActualSchemeStalkPointProductSheaf I) (x : X) :
    nativeActualSchemeModuleStalk M x ⟶ I x :=
  ModuleCat.ofHom
    { toFun := fun z => nativeActualSchemeStalkPointProductEvalAddMap f x z
      map_add' := map_add (nativeActualSchemeStalkPointProductEvalAddMap f x)
      map_smul' := nativeActualSchemeStalkPointProductEvalAddMap_smul f x }

theorem nativeActualSchemeStalkPointProductRead_germ
    (f : M ⟶ nativeActualSchemeStalkPointProductSheaf I) {V : X.Opens}
    {x : X} (hx : x ∈ V) (z : chartSections V M) :
    nativeActualSchemeStalkPointProductRead f x (nativeActualSchemeAdditiveGerm M hx z) =
      nativeActualSchemeStalkPointProductEval f hx z :=
  nativeActualSchemeStalkPointProductEvalAddMap_germ f hx z

#print axioms nativeActualSchemeStalkPointProductEvalAddMap_smul
#print axioms nativeActualSchemeStalkPointProductRead
#print axioms nativeActualSchemeStalkPointProductRead_germ
end HigherReconstruction.D5ActualAffine
end
