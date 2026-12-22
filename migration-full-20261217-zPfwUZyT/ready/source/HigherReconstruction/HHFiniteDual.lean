import HigherReconstruction.HHOppositeCochains

/-!
# Finite-dimensional duality with the action order checked

Only the codomain T has to be finite-dimensional to turn transposition
of Hom(S,T) into an equivalence. For the simple-pair application we shall
also use finite-dimensionality of S to prove simplicity of both duals.
-/
namespace HigherReconstruction.HHArityCone.Opposite
open BarTriangular HHBarMap MulOpposite
noncomputable section
variable {k R S T : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]

abbrev DualOf (k S : Type*) [Field k] [AddCommGroup S] [Module k S] := S →ₗ[k] k

def transposeL (k S T : Type*) [Field k] [AddCommGroup S] [Module k S]
    [AddCommGroup T] [Module k T] :
    (S →ₗ[k] T) →ₗ[k] (DualOf k T →ₗ[k] DualOf k S) where
  toFun f := LinearMap.lcomp k k f
  map_add' f h := by
    apply LinearMap.ext
    intro ξ
    apply LinearMap.ext
    intro s
    exact map_add ξ (f s) (h s)
  map_smul' a f := by
    apply LinearMap.ext
    intro ξ
    apply LinearMap.ext
    intro s
    exact map_smul ξ a (f s)

theorem dual_separates (x y : S) (h : ∀ ξ : DualOf k S, ξ x = ξ y) : x = y := by
  let B := Module.Free.chooseBasis k S
  apply B.repr.injective
  ext a
  exact h (B.coord a)

theorem dual_coordinates [FiniteDimensional k S] (ξ : DualOf k S) :
    ξ = ∑ i, ξ ((Module.finBasis k S) i) • (Module.finBasis k S).coord i := by
  let B := Module.finBasis k S
  apply B.ext
  intro j
  change ξ (B j) = (∑ i, ξ (B i) • B.coord i) (B j)
  simp [LinearMap.sum_apply, Module.Basis.coord_apply, Finsupp.single_apply]

def evalL (k S : Type*) [Field k] [AddCommGroup S] [Module k S] : S →ₗ[k] DualOf k (DualOf k S) :=
  LinearMap.flip (LinearMap.id : DualOf k S →ₗ[k] DualOf k S)

theorem eval_surjective [FiniteDimensional k S] : Function.Surjective (evalL k S) := by
  intro L
  let B := Module.finBasis k S
  refine ⟨∑ i, L (B.coord i) • B i, ?_⟩
  apply LinearMap.ext
  intro ξ
  change ξ (∑ i, L (B.coord i) • B i) = L ξ
  calc
    _ = ∑ i, ξ (B i) • L (B.coord i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, smul_eq_mul,mul_comm]
    _ = L (∑ i, ξ (B i) • B.coord i) := by rw [map_sum]; simp only [map_smul]
    _ = L ξ := congrArg L (dual_coordinates ξ).symm

def evalIso (k S : Type*) [Field k] [AddCommGroup S] [Module k S] [FiniteDimensional k S] :
    S ≃ₗ[k] DualOf k (DualOf k S) :=
  LinearEquiv.ofBijective (evalL k S)
    ⟨fun x y e => dual_separates (k:=k) x y (fun ξ => LinearMap.congr_fun e ξ), eval_surjective⟩

theorem transpose_bijective [FiniteDimensional k T] :
    Function.Bijective (transposeL k S T) := by
  constructor
  · intro f g h
    apply LinearMap.ext
    intro x
    apply dual_separates (k:=k)
    intro ξ
    exact LinearMap.congr_fun (LinearMap.congr_fun h ξ) x
  · intro L
    refine ⟨(evalIso k T).symm.toLinearMap.comp L.flip, ?_⟩
    apply LinearMap.ext
    intro ξ
    apply LinearMap.ext
    intro s
    exact LinearMap.congr_fun ((evalIso k T).apply_symm_apply (L.flip s)) ξ

def transpose (k S T : Type*) [Field k] [AddCommGroup S] [Module k S]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T] :
    (S →ₗ[k] T) ≃ₗ[k] (DualOf k T →ₗ[k] DualOf k S) :=
  LinearEquiv.ofBijective _ transpose_bijective

@[simp] theorem transpose_eval [FiniteDimensional k T] (f : S →ₗ[k] T)
    (ξ : DualOf k T) (s : S) : transpose k S T f ξ s = ξ (f s) := rfl

def dualAct (U : RightAct k R S) : RightAct k Rᵐᵒᵖ (DualOf k S) where
  act := (transposeL k S S).comp (U.act.comp (opLinearEquiv k).symm.toLinearMap)
  one ξ := by
    apply LinearMap.ext
    intro s
    change ξ (U.act (unop 1) s) = ξ s
    rw [unop_one, U.one]
  mul a b ξ := by
    apply LinearMap.ext
    intro s
    change ξ (U.act (unop (a*b)) s) = ξ (U.act (unop a) (U.act (unop b) s))
    rw [unop_mul, U.mul]

@[simp] theorem dualAct_eval (U : RightAct k R S) (a : Rᵐᵒᵖ) (ξ : DualOf k S) (s : S) :
    (dualAct U).act a ξ s = ξ (U.act (unop a) s) := rfl

def dualSwap [FiniteDimensional k T] (U : RightAct k R S) (W : RightAct k R T) :
    Swap (homActions U W) (homActions (dualAct W) (dualAct U)) where
  e := transpose k S T
  left _ _ := rfl
  right _ _ := rfl

/-- The transposed coefficient exchanges *both* actions, in the intended order. -/
theorem transpose_actions [FiniteDimensional k T] (U : RightAct k R S) (W : RightAct k R T)
    (a b : R) (f : S →ₗ[k] T) (ξ : DualOf k T) (s : S) :
    let D' := homActions (dualAct W) (dualAct U)
    D'.left (op b) (D'.right (op a) (transpose k S T f)) ξ s = ξ (W.act b (f (U.act a s))) := rfl

end
end HigherReconstruction.HHArityCone.Opposite
