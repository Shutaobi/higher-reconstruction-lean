import D5ActualModuleUniqueSectionFactorAdditive

/-! The preimage component maps commute with true module restriction
and are linear over the actual structure-sheaf ring on each open.
Thus their factorization is an ordinary sheaf-module arrow. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} {A B E : X.Modules} (a : A ⟶ B) (b : E ⟶ B)
variable (pre : ∀ (V : X.Opensᵒᵖ) (z : chartSections V.unop E),
  ∃ x : chartSections V.unop A, a.val.app V x = b.val.app V z)
variable (inj : ∀ V : X.Opensᵒᵖ, Function.Injective
  (fun x : chartSections V.unop A => a.val.app V x))

local notation "L" => nativeActualModuleUniqueSectionFactorAdditive a b pre inj
local notation "read" => nativeActualModuleUniqueSectionFactorAdditive_read a b pre inj

def nativeActualModuleUniqueSectionFactorNat : E.val.presheaf ⟶ A.val.presheaf where
  app V := AddCommGrpCat.ofHom (L V)
  naturality {U V} q := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    change L V (E.val.presheaf.map q z) = A.val.presheaf.map q (L U z)
    apply inj V
    calc
      a.val.app V (L V (E.val.presheaf.map q z)) = b.val.app V (E.val.presheaf.map q z) :=
        read V _
      _ = B.val.presheaf.map q (b.val.app U z) :=
        PresheafOfModules.naturality_apply b.val q z
      _ = B.val.presheaf.map q (a.val.app U (L U z)) :=
        congrArg (fun y : chartSections U.unop B => B.val.presheaf.map q y) (read U z).symm
      _ = a.val.app V (A.val.presheaf.map q (L U z)) :=
        (PresheafOfModules.naturality_apply a.val q (L U z)).symm

def nativeActualModuleUniqueSectionFactor : E ⟶ A := by
  refine ⟨PresheafOfModules.homMk (nativeActualModuleUniqueSectionFactorNat a b pre inj) ?_⟩
  intro V r z
  change L V (r • z) = r • L V z
  apply inj V
  calc
    a.val.app V (L V (r • z)) = b.val.app V (r • z) := read V _
    _ = r • b.val.app V z := map_smul (b.val.app V).hom r z
    _ = r • a.val.app V (L V z) :=
      congrArg (fun y : chartSections V.unop B => r • y) (read V z).symm
    _ = a.val.app V (r • L V z) := (map_smul (a.val.app V).hom r (L V z)).symm

theorem nativeActualModuleUniqueSectionFactor_commutes :
    nativeActualModuleUniqueSectionFactor a b pre inj ≫ a = b := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro z
  exact read V z

#print axioms nativeActualModuleUniqueSectionFactorNat
#print axioms nativeActualModuleUniqueSectionFactor
#print axioms nativeActualModuleUniqueSectionFactor_commutes
end HigherReconstruction.D5ActualAffine
end
