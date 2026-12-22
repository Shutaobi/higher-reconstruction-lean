import D5ActualSchemeModuleGermScalarIndependence

/-! The canonical scalar operation on the actual additive stalk:
choose representatives on one genuine neighborhood, multiply there,
and pass to the same additive germ. The read theorem removes
the choice on every literal representative. Module laws are separate. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

structure NativeActualSchemeStalkScalarRepresentative (M : X.Modules) (x : X)
    (a : X.presheaf.stalk x) (z : TopCat.Presheaf.stalk M.val.presheaf x) where
  W : X.Opens
  mem : x ∈ W
  r : chartRing W
  m : chartSections W M
  reads_r : X.presheaf.germ W x mem r = a
  reads_m : TopCat.Presheaf.germ M.val.presheaf W x mem m = z

theorem nativeActualSchemeStalkScalarRepresentative_exists (M : X.Modules) (x : X)
    (a : X.presheaf.stalk x) (z : TopCat.Presheaf.stalk M.val.presheaf x) :
    Nonempty (NativeActualSchemeStalkScalarRepresentative M x a z) := by
  let O := X.presheaf
  let F := M.val.presheaf
  obtain ⟨U, hu, r, hr⟩ := TopCat.Presheaf.germ_exist O x a
  obtain ⟨V, hv, m, hm⟩ := TopCat.Presheaf.germ_exist F x z
  let W := U ⊓ V
  let hx : x ∈ W := ⟨hu, hv⟩
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ V := homOfLE inf_le_right
  exact ⟨⟨W, hx, (O.map i.op).hom r, F.map j.op m,
    (TopCat.Presheaf.germ_res_apply O i x hx r).trans hr,
    (TopCat.Presheaf.germ_res_apply F j x hx m).trans hm⟩⟩

def nativeActualSchemeModuleStalkScalarOperation (M : X.Modules) (x : X)
    (a : X.presheaf.stalk x) (z : TopCat.Presheaf.stalk M.val.presheaf x) :
    TopCat.Presheaf.stalk M.val.presheaf x :=
  let e := Classical.choice (nativeActualSchemeStalkScalarRepresentative_exists M x a z)
  TopCat.Presheaf.germ M.val.presheaf e.W x e.mem (e.r • e.m)

theorem nativeActualSchemeModuleStalkScalarOperation_germ (M : X.Modules) (x : X)
    (V : X.Opens) (hx : x ∈ V) (r : chartRing V) (z : chartSections V M) :
    nativeActualSchemeModuleStalkScalarOperation M x
        (X.presheaf.germ V x hx r) (TopCat.Presheaf.germ M.val.presheaf V x hx z) =
      TopCat.Presheaf.germ M.val.presheaf V x hx (r • z) := by
  let a := X.presheaf.germ V x hx r
  let b := TopCat.Presheaf.germ M.val.presheaf V x hx z
  let e := Classical.choice (nativeActualSchemeStalkScalarRepresentative_exists M x a b)
  exact nativeActualSchemeModuleGerm_smul_independent M x e.mem hx e.r r e.m z
    e.reads_r e.reads_m

#print axioms nativeActualSchemeStalkScalarRepresentative_exists
#print axioms nativeActualSchemeModuleStalkScalarOperation
#print axioms nativeActualSchemeModuleStalkScalarOperation_germ
end HigherReconstruction.D5ActualAffine
end
