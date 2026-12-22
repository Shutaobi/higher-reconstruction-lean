import D5ActualOriginalCechProductModuleMaps

/-! An ordinary scheme-module arrow with specified unique preimages
of the relevant sections yields additive component maps. The image
requirement is only for one specified arrow, not all target sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} {A B E : X.Modules} (a : A ⟶ B) (b : E ⟶ B)
variable (pre : ∀ (V : X.Opensᵒᵖ) (z : chartSections V.unop E),
  ∃ x : chartSections V.unop A, a.val.app V x = b.val.app V z)
variable (inj : ∀ V : X.Opensᵒᵖ, Function.Injective
  (fun x : chartSections V.unop A => a.val.app V x))

def nativeActualModuleUniqueSectionFactorValue
    (V : X.Opensᵒᵖ) (z : chartSections V.unop E) : chartSections V.unop A :=
  (pre V z).choose

theorem nativeActualModuleUniqueSectionFactorValue_read
    (V : X.Opensᵒᵖ) (z : chartSections V.unop E) :
    a.val.app V (nativeActualModuleUniqueSectionFactorValue a b pre V z) = b.val.app V z :=
  (pre V z).choose_spec

def nativeActualModuleUniqueSectionFactorAdditive (V : X.Opensᵒᵖ) :
    chartSections V.unop E →+ chartSections V.unop A where
  toFun := nativeActualModuleUniqueSectionFactorValue a b pre V
  map_zero' := by
    apply inj V
    exact (nativeActualModuleUniqueSectionFactorValue_read a b pre V 0).trans
      ((map_zero (b.val.app V).hom).trans (map_zero (a.val.app V).hom).symm)
  map_add' x y := by
    apply inj V
    let f := nativeActualModuleUniqueSectionFactorValue a b pre V
    calc
      a.val.app V (f (x + y)) = b.val.app V (x + y) :=
        nativeActualModuleUniqueSectionFactorValue_read a b pre V (x + y)
      _ = b.val.app V x + b.val.app V y := map_add (b.val.app V).hom x y
      _ = a.val.app V (f x) + a.val.app V (f y) :=
        congrArg₂ (· + ·) (nativeActualModuleUniqueSectionFactorValue_read a b pre V x).symm
          (nativeActualModuleUniqueSectionFactorValue_read a b pre V y).symm
      _ = a.val.app V (f x + f y) := (map_add (a.val.app V).hom (f x) (f y)).symm

theorem nativeActualModuleUniqueSectionFactorAdditive_read
    (V : X.Opensᵒᵖ) (z : chartSections V.unop E) :
    a.val.app V (nativeActualModuleUniqueSectionFactorAdditive a b pre inj V z) = b.val.app V z :=
  nativeActualModuleUniqueSectionFactorValue_read a b pre V z

#print axioms nativeActualModuleUniqueSectionFactorAdditive
#print axioms nativeActualModuleUniqueSectionFactorAdditive_read
end HigherReconstruction.D5ActualAffine
end
