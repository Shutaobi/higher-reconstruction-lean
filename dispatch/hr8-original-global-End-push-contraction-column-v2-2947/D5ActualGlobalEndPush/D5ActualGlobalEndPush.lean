import D5ActualGlobalSectionBaseMap
import D5ActualStructureModuleUnitNormalization

/-! The actual push on End for the fixed affine target is evaluation
on the global section module with its original scalar dictionary.
It does not assert injectivity or surjectivity of that evaluation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : Type u} [CommRing R]

theorem nativeActualGlobalRingRestriction_id (a : chartRing (⊤ : X.Opens)) :
    nativeActualOpenRingRestriction (⊤ : X.Opens) ⊤ le_top a = a := by
  have h : (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op = 𝟙 (op (⊤ : X.Opens)) :=
    Subsingleton.elim _ _
  change (X.presheaf.map (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op).hom a = a
  rw [h, CategoryTheory.Functor.map_id]
  rfl

def nativeActualGlobalEndPush (a : R →+* chartRing (⊤ : X.Opens)) (T : X.Modules) :
    letI := nativeActualGlobalEndBaseAlgebra a T
    letI := nativeActualGlobalSectionBaseModule a T
    End T →ₐ[R] Module.End R (NativeActualGlobalSections T) := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalSectionBaseModule a T
  refine { toFun := nativeActualGlobalSectionBaseMap a
           map_zero' := rfl
           map_one' := rfl
           map_mul' _ _ := rfl
           map_add' _ _ := rfl
           commutes' := ?_ }
  intro r
  apply LinearMap.ext
  intro x
  change evalLinear (⊤ : X.Opens) T (nativeActualGlobalEnd_scalar T (a r)) x = a r • x
  rw [nativeActualGlobalEnd_scalar_reads, nativeActualGlobalRingRestriction_id]

theorem nativeActualGlobalEndPush_apply (a : R →+* chartRing (⊤ : X.Opens))
    (T : X.Modules) (f : End T) (x : NativeActualGlobalSections T) :
    nativeActualGlobalEndPush a T f x = evalLinear (⊤ : X.Opens) T f x := rfl

theorem nativeActualGlobalEndPush_reads_original_mark (a : R →+* chartRing (⊤ : X.Opens))
    {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (e₀ : End T) (mark : p ≫ j = e₀) (x : NativeActualGlobalSections T) :
    nativeActualGlobalEndPush a T e₀ x =
      nativeActualGlobalSectionBaseMap a j (nativeActualGlobalSectionBaseMap a p x) := by
  rw [← mark]
  exact nativeActualGlobalSectionBaseMap_comp_apply a p j x

#print axioms nativeActualGlobalRingRestriction_id
#print axioms nativeActualGlobalEndPush
#print axioms nativeActualGlobalEndPush_apply
#print axioms nativeActualGlobalEndPush_reads_original_mark
end HigherReconstruction.D5ActualAffine
end
