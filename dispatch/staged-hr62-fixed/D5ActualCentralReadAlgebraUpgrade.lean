import Mathlib.RingTheory.TensorProduct.Basic

/-! Install the specified scalar map using the actual target algebra
through a prescribed ring equivalence. The resulting algebra upgrade
has the same underlying equivalence and the original left scalars,
as certified by their literal readback. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u
variable {D E E' : Type u} [CommRing D] [Ring E] [Ring E'] [Algebra D E']
variable (F : E ≃+* E') (α : D →+* E)
variable (reads : ∀ d : D, F (α d) = algebraMap D E' d)

def nativeActualAlgebraFromCentralRead : Algebra D E where
  toSMul := α.toModule.toSMul
  algebraMap := α
  commutes' d x := by
    apply F.injective
    rw [map_mul, map_mul, reads, Algebra.commutes]
  smul_def' _ _ := rfl

def nativeActualCentralReadAlgEquiv :
    letI : Algebra D E := nativeActualAlgebraFromCentralRead F α reads
    E ≃ₐ[D] E' :=
  letI : Algebra D E := nativeActualAlgebraFromCentralRead F α reads
  { F with commutes' := reads }

theorem nativeActualCentralReadAlgEquiv_apply (x : E) : nativeActualCentralReadAlgEquiv F α reads x = F x := rfl

theorem nativeActualCentralRead_preserves_left_tower
    {A : Type u} [CommRing A] [Algebra A D] [Algebra A E]
    (left : ∀ b : A, α (algebraMap A D b) = algebraMap A E b) :
    letI : Algebra D E := nativeActualAlgebraFromCentralRead F α reads
    IsScalarTower A D E := by
  letI : Algebra D E := nativeActualAlgebraFromCentralRead F α reads
  exact IsScalarTower.of_algebraMap_eq (fun b => (left b).symm)

#print axioms nativeActualAlgebraFromCentralRead
#print axioms nativeActualCentralReadAlgEquiv_apply
#print axioms nativeActualCentralRead_preserves_left_tower
end HigherReconstruction.D5ActualAffine
end
