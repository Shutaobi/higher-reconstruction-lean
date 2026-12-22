import D5ActualMeetFunctionalRankOneMorphism
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-! The finite evaluation is a morphism in the actual module-sheaf
category, from a finite direct sum of the same T to its own End
sheaf. On the literal sum of included sections it reads the exact
sum of their rank-one images. No global sections exactness is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable {X : Scheme.{u}} {T : X.Modules} {n : ℕ}

abbrev nativeActualFunctionalFiniteSource (T : X.Modules) (n : ℕ) : X.Modules :=
  ⨁ (fun _ : Fin n => T)

def nativeActualFunctionalFiniteSourceInclusion (T : X.Modules) (i : Fin n) :
    T ⟶ nativeActualFunctionalFiniteSource T n :=
  biproduct.ι (fun _ : Fin n => T) i

def nativeActualFunctionalFiniteEvaluation (p : Fin n → (T ⟶ nativeStructureModule X)) :
    nativeActualFunctionalFiniteSource T n ⟶ nativeActualMeetEndModuleSheaf T :=
  biproduct.desc (f := fun _ : Fin n => T) (fun i => nativeActualFunctionalRankOneMorphism (p i))

theorem nativeActualFunctionalFiniteEvaluation_inclusion
    (p : Fin n → (T ⟶ nativeStructureModule X)) (i : Fin n) :
    nativeActualFunctionalFiniteSourceInclusion T i ≫ nativeActualFunctionalFiniteEvaluation p =
      nativeActualFunctionalRankOneMorphism (p i) :=
  biproduct.ι_desc (f := fun _ : Fin n => T) (fun i => nativeActualFunctionalRankOneMorphism (p i)) i

def nativeActualFunctionalFiniteSourceSection (W : X.Opens) (v : Fin n → chartSections W T) :
    chartSections W (nativeActualFunctionalFiniteSource T n) :=
  ∑ i, (nativeActualFunctionalFiniteSourceInclusion T i).val.app (op W) (v i)

theorem nativeActualFunctionalFiniteEvaluation_sections
    (p : Fin n → (T ⟶ nativeStructureModule X))
    (W : X.Opens) (v : Fin n → chartSections W T) :
    ((nativeActualFunctionalFiniteEvaluation p).val.app (op W)
      (nativeActualFunctionalFiniteSourceSection W v) : End (nativeActualMeetCoefficientSheaf W T)) =
      ∑ i, nativeActualMeetFunctionalRankOne W (p i) (v i) := by
  let E := nativeActualMeetEndModuleSheaf T
  let Φ := nativeActualFunctionalFiniteEvaluation p
  let q : chartSections W (nativeActualFunctionalFiniteSource T n) →ₗ[chartRing W]
      chartSections W E := (Φ.val.app (op W)).hom
  let s (i : Fin n) : chartSections W (nativeActualFunctionalFiniteSource T n) :=
    (nativeActualFunctionalFiniteSourceInclusion T i).val.app (op W) (v i)
  change q (∑ i : Fin n, s i) = ∑ i, nativeActualMeetFunctionalRankOne W (p i) (v i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    q (s i) = (nativeActualFunctionalRankOneMorphism (p i)).val.app (op W) (v i) :=
      congrArg (fun g : T ⟶ E => g.val.app (op W) (v i))
        (nativeActualFunctionalFiniteEvaluation_inclusion p i)
    _ = _ := nativeActualFunctionalRankOneMorphism_sections W (p i) (v i)

#print axioms nativeActualFunctionalFiniteEvaluation
#print axioms nativeActualFunctionalFiniteEvaluation_inclusion
#print axioms nativeActualFunctionalFiniteEvaluation_sections
end HigherReconstruction.D5ActualAffine
end
