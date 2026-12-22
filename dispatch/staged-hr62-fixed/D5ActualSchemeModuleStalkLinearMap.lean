import D5ActualSchemeModuleStalkModule
import D5ActualSchemeModuleStalkAddMap

/-! The actual additive stalk map of a sheaf morphism preserves that
same stalk-ring action. This uses its original linear evaluation on
one common genuine neighborhood for a scalar and a module germ. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {M N : X.Modules}

local notation "SAct" => nativeActualSchemeModuleStalkScalarOperation
local notation "sRead" => nativeActualSchemeModuleStalkScalarOperation_reads

theorem nativeActualSchemeModuleStalkAddMap_smul (f : M ⟶ N) (x : X)
    (a : X.presheaf.stalk x) (z : nativeActualSchemeModuleUnderlyingStalk M x) :
    nativeActualSchemeModuleStalkAddMap f x (SAct M x a z) =
      SAct N x a (nativeActualSchemeModuleStalkAddMap f x z) := by
  obtain ⟨p⟩ := nativeActualSchemeStalkScalarRepresentative_exists M x a z
  let g := nativeActualSchemeModuleStalkAddMap f x
  let k := f.val.app (op p.W)
  let gM := nativeActualSchemeAdditiveGerm M p.mem
  let gN := nativeActualSchemeAdditiveGerm N p.mem
  have hk : k (p.r • p.m) = p.r • k p.m := k.hom.map_smul p.r p.m
  have hz : gN (k p.m) = g z :=
    (nativeActualSchemeModuleStalkAddMap_germ f p.mem p.m).symm.trans
      (congrArg (fun t : nativeActualSchemeModuleUnderlyingStalk M x => g t) p.reads_m)
  calc
    _ = g (gM (p.r • p.m)) :=
      congrArg (fun t : nativeActualSchemeModuleUnderlyingStalk M x => g t)
        (sRead M p.mem p.reads_r p.reads_m)
    _ = gN (k (p.r • p.m)) := nativeActualSchemeModuleStalkAddMap_germ f p.mem (p.r • p.m)
    _ = gN (p.r • k p.m) := congrArg gN hk
    _ = _ := (sRead N p.mem p.reads_r hz).symm

def nativeActualSchemeModuleStalkMap (f : M ⟶ N) (x : X) :
    nativeActualSchemeModuleStalk M x ⟶ nativeActualSchemeModuleStalk N x :=
  ModuleCat.ofHom
    { toFun := fun z => nativeActualSchemeModuleStalkAddMap f x z
      map_add' := map_add (nativeActualSchemeModuleStalkAddMap f x)
      map_smul' := nativeActualSchemeModuleStalkAddMap_smul f x }

theorem nativeActualSchemeModuleStalkMap_germ (f : M ⟶ N)
    {V : X.Opens} {x : X} (hx : x ∈ V) (z : chartSections V M) :
    nativeActualSchemeModuleStalkMap f x (nativeActualSchemeAdditiveGerm M hx z) =
      nativeActualSchemeAdditiveGerm N hx (f.val.app (op V) z) :=
  nativeActualSchemeModuleStalkAddMap_germ f hx z

#print axioms nativeActualSchemeModuleStalkAddMap_smul
#print axioms nativeActualSchemeModuleStalkMap
#print axioms nativeActualSchemeModuleStalkMap_germ
end HigherReconstruction.D5ActualAffine
end
