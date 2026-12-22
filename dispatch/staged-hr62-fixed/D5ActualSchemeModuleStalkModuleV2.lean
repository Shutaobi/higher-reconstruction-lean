import D5ActualSchemeStalkScalarDistributivity

/-! The actual module on the existing additive stalk. This only
installs the already checked local germ action; there is no choice
of a different module carrier or hypothesis of injectivity. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualSchemeModuleStalkModule (M : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (TopCat.Presheaf.stalk M.val.presheaf x) where
  smul := nativeActualSchemeModuleStalkScalarOperation M x
  one_smul := nativeActualSchemeModuleStalkScalarOperation_one M x
  mul_smul := nativeActualSchemeModuleStalkScalarOperation_mul_smul M x
  zero_smul := nativeActualSchemeModuleStalkScalarOperation_zero M x
  smul_zero := nativeActualSchemeModuleStalkScalarOperation_smul_zero M x
  add_smul := nativeActualSchemeModuleStalkScalarOperation_add_smul M x
  smul_add := nativeActualSchemeModuleStalkScalarOperation_smul_add M x

abbrev nativeActualSchemeModuleStalk (M : X.Modules) (x : X) :
    ModuleCat.{u} (X.presheaf.stalk x) := by
  letI : Module (X.presheaf.stalk x) (TopCat.Presheaf.stalk M.val.presheaf x) :=
    nativeActualSchemeModuleStalkModule M x
  exact ModuleCat.of (X.presheaf.stalk x) (TopCat.Presheaf.stalk M.val.presheaf x)

theorem nativeActualSchemeModuleStalk_smul_germ (M : X.Modules)
    {V : X.Opens} {x : X} (hx : x ∈ V) (r : chartRing V) (m : chartSections V M) :
    letI : Module (X.presheaf.stalk x) (TopCat.Presheaf.stalk M.val.presheaf x) :=
      nativeActualSchemeModuleStalkModule M x
    nativeActualSchemeRingGerm hx r • nativeActualSchemeAdditiveGerm M hx m =
      nativeActualSchemeAdditiveGerm M hx (r • m) :=
  nativeActualSchemeModuleStalkScalarOperation_germ M x V hx r m

#print axioms nativeActualSchemeModuleStalkModule
#print axioms nativeActualSchemeModuleStalk
#print axioms nativeActualSchemeModuleStalk_smul_germ
end HigherReconstruction.D5ActualAffine
end
