import D5ActualFunctionalFiniteEvaluationMorphism
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! The chosen finite evaluation source is its genuine biproduct.
Its actual sections are reconstructed by the same inclusion
sections already used for evaluation, not by a replacement product. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable {X : Scheme.{u}} {T : X.Modules} {n : ℕ}

def nativeActualFunctionalFiniteSourceProjection (T : X.Modules) (i : Fin n) :
    nativeActualFunctionalFiniteSource T n ⟶ T :=
  biproduct.π (fun _ : Fin n => T) i

theorem nativeActualFunctionalFiniteSourceSection_reconstruct (W : X.Opens)
    (x : chartSections W (nativeActualFunctionalFiniteSource T n)) :
    nativeActualFunctionalFiniteSourceSection W
      (fun i => (nativeActualFunctionalFiniteSourceProjection T i).val.app (op W) x) = x := by
  let B := nativeActualFunctionalFiniteSource T n
  let p (i : Fin n) : B ⟶ T := nativeActualFunctionalFiniteSourceProjection T i
  let j (i : Fin n) : T ⟶ B := nativeActualFunctionalFiniteSourceInclusion T i
  let e := SheafOfModules.evaluation.{u} X.ringCatSheaf (op W)
  letI : e.Additive :=
    show (SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.evaluation X.ringCatSheaf.val (op W)).Additive from inferInstance
  let a : (B ⟶ B) →+ chartSections W B :=
    { toFun := fun f => e.map f x
      map_zero' := by
        change e.map (0 : B ⟶ B) x = 0
        exact congrArg (fun h : e.obj B ⟶ e.obj B => h x) (e.map_zero B B)
      map_add' := by
        intro f g
        change e.map (f + g) x = e.map f x + e.map g x
        exact congrArg (fun h : e.obj B ⟶ e.obj B => h x) (e.map_add (f := f) (g := g)) }
  have total : (∑ i : Fin n, p i ≫ j i) = 𝟙 B :=
    biproduct.total (f := fun _ : Fin n => T)
  calc
    _ = ∑ i : Fin n, a (p i ≫ j i) := rfl
    _ = a (∑ i : Fin n, p i ≫ j i) := (map_sum a _ _).symm
    _ = a (𝟙 B) := congrArg (fun g : B ⟶ B => a g) total
    _ = x := by
      change e.map (𝟙 B) x = x
      exact congrArg (fun h : e.obj B ⟶ e.obj B => h x) (e.map_id B)

#print axioms nativeActualFunctionalFiniteSourceProjection
#print axioms nativeActualFunctionalFiniteSourceSection_reconstruct
end HigherReconstruction.D5ActualAffine
end
