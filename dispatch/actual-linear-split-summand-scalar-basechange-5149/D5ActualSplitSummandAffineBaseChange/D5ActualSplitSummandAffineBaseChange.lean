import D5ActualLinearEquivOnSplitSummands

/-! An actual affine tensor isomorphism restricts to the very same
split summands if the two unit squares agree. The argument is on
pure tensors and uses no flatness of the scalar morphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {R S M M₀ N N₀ : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module R M] [AddCommGroup M₀] [Module R M₀]
variable [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
variable [AddCommGroup N₀] [Module R N₀] [Module S N₀] [IsScalarTower R S N₀]

theorem actualSplitSummand_isBaseChange
    (f : M →ₗ[R] N) (f₀ : M₀ →ₗ[R] N₀) (h : IsBaseChange S f)
    (j : M₀ →ₗ[R] M) (p : M →ₗ[R] M₀) (j' : N₀ →ₗ[S] N) (p' : N →ₗ[S] N₀)
    (s : ∀ x : M₀, p (j x) = x) (s' : ∀ y : N₀, p' (j' y) = y)
    (readJ : ∀ x : M₀, j' (f₀ x) = f (j x)) (readP : ∀ x : M, f₀ (p x) = p' (f x)) :
    IsBaseChange S f₀ := by
  let J := LinearMap.baseChange S j
  let P := LinearMap.baseChange S p
  let F := p'.comp (h.equiv.toLinearMap.comp J)
  have hF (a : S) (x : M₀) : F (a ⊗ₜ[R] x) = a • f₀ x := by
    change p' (h.equiv (LinearMap.baseChange S j (a ⊗ₜ[R] x))) = _
    have hv : p' (f (j x)) = f₀ x :=
      (congrArg p' (readJ x).symm).trans (s' (f₀ x))
    rw [LinearMap.baseChange_tmul, h.equiv_tmul, map_smul, hv]
  have hS (z : S ⊗[R] M₀) : P (J z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a x => simp only [J, P, LinearMap.baseChange_tmul, s]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hJ (z : S ⊗[R] M₀) : j' (F z) = h.equiv (J z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a x => simp only [J, hF, map_smul, readJ, LinearMap.baseChange_tmul, h.equiv_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hP (z : S ⊗[R] M) : F (P z) = p' (h.equiv z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a x => simp only [P, LinearMap.baseChange_tmul, hF, h.equiv_tmul, map_smul, readP]
    | add x y hx hy => simp only [map_add, hx, hy]
  let E := actualLinearEquivOnSplitSummands h.equiv F J P j' p' hS s' hJ hP
  apply IsBaseChange.of_equiv E
  intro x
  change F ((1 : S) ⊗ₜ[R] x) = f₀ x
  rw [hF, one_smul]

#print axioms actualSplitSummand_isBaseChange
end HigherReconstruction.D5ActualAffine
end
