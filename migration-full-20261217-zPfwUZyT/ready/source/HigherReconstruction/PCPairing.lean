import HigherReconstruction.PCBarField

/-!
# Continuity of the augmentation induced by an R-bilinear pairing

The pairing is reduced on BOTH input modules and on the coefficient
target, using actual I^n-submodules. This is not an assumed extension
of a linear functional on a dense subspace of the completed tensor.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Pairing
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open scoped TensorProduct Pointwise
universe u
variable (k : Type u) [Field k] {R N M L : Type u}
  [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
  [AddCommGroup L] [Module k L] [Module R L] [IsScalarTower k R L]
variable (I : Ideal R) (p : N →ₗ[R] M →ₗ[R] L)

section Descend
omit [Algebra k R] [Module k N] [Module k M] [Module k L]
  [IsScalarTower k R N] [IsScalarTower k R M] [IsScalarTower k R L]

theorem preserves_power (f : M →ₗ[R] L) (n : ℕ) :
    ModulePower R M I n ≤ (ModulePower R L I n).comap f := by
  apply Submodule.smul_le.mpr
  intro r hr x _
  change f (r • x) ∈ ModulePower R L I n
  rw [map_smul]
  exact Submodule.smul_mem_smul hr (Submodule.mem_top : f x ∈ (⊤ : Submodule R L))

def half (n : ℕ) : N →ₗ[R] ModuleQuot R M I n →ₗ[R] ModuleQuot R L I n where
  toFun x := (ModulePower R M I n).mapQ (ModulePower R L I n) (p x) (preserves_power I (p x) n)
  map_add' x y := by
    apply LinearMap.ext; intro z
    obtain ⟨m,rfl⟩ := (ModulePower R M I n).mkQ_surjective z
    change (ModulePower R L I n).mkQ (p (x+y) m) =
      (ModulePower R L I n).mkQ (p x m) + (ModulePower R L I n).mkQ (p y m)
    rw [map_add,LinearMap.add_apply,map_add]
  map_smul' r x := by
    apply LinearMap.ext; intro z
    obtain ⟨m,rfl⟩ := (ModulePower R M I n).mkQ_surjective z
    change (ModulePower R L I n).mkQ (p (r • x) m) = r • (ModulePower R L I n).mkQ (p x m)
    rw [map_smul,LinearMap.smul_apply,map_smul]

def fiber (n : ℕ) :
    ModuleQuot R N I n →ₗ[R] ModuleQuot R M I n →ₗ[R] ModuleQuot R L I n :=
  (ModulePower R N I n).liftQ (half I p n) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext; intro z
    obtain ⟨m,rfl⟩ := (ModulePower R M I n).mkQ_surjective z
    change (ModulePower R L I n).mkQ (p x m) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact preserves_power I (p.flip m) n hx)

end Descend

def linear : N ⊗[k] M →ₗ[k] L :=
  TensorProduct.lift (LinearMap.mk₂ k (fun x y => p x y)
    (fun x y z => by dsimp only; rw [map_add,LinearMap.add_apply])
    (fun c x y => by
      dsimp only
      rw [← algebraMap_smul R c x,map_smul,LinearMap.smul_apply,algebraMap_smul])
    (fun x y z => map_add (p x) y z)
    (fun c x y => by dsimp only; rw [← algebraMap_smul R c y,map_smul,algebraMap_smul]))

theorem linear_tmul (x : N) (y : M) : linear k p (x ⊗ₜ[k] y) = p x y := rfl

def reduced (n : ℕ) :
    ModuleQuot R N I n ⊗[k] ModuleQuot R M I n →ₗ[k] ModuleQuot R L I n :=
  linear k (fiber I p n)

theorem reduced_tmul (n : ℕ) (x : N) (y : M) :
    reduced k I p n (moduleMk k R N I n x ⊗ₜ[k] moduleMk k R M I n y) =
      moduleMk k R L I n (p x y) := rfl

theorem reduce_natural (n : ℕ) (z : Two k R N M 0) :
    reduced k I p n (reduceTwo (quotientArrow k R N I n) (quotientArrow k R M I n) 0 z) =
    moduleMk k R L I n (linear k p z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul x y => exact reduced_tmul k I p n x y

theorem reduced_down (n : ℕ) (z : Left k R N I 0 (n+1) ⊗[k] ModuleQuot R M I (n+1)) :
    moduleDown k R L I (Nat.le_succ n) (reduced k I p (n+1) z) =
      reduced k I p n ((leftChart k R N I 0).bond (moduleChart k R M I) n z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    obtain ⟨a,rfl⟩ := moduleMk_surj k R N I (n+1) x
    obtain ⟨b,rfl⟩ := moduleMk_surj k R M I (n+1) y
    rfl

theorem linear_diff (z : Two k R N M 1) : linear k p (diff k R N M 0 z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add,hx,hy,zero_add]
  | tmul a y =>
    induction a using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul,map_zero]
    | add _ _ hx hy => simp only [TensorProduct.add_tmul,map_add,hx,hy,zero_add]
    | tmul x r =>
      rw [diff_tmul,D_zero,last_zero_tmul,map_add,map_smul,sign_succ,sign_zero,neg_smul,one_smul,
        linear_tmul,linear_tmul,map_smul,LinearMap.smul_apply,map_smul,add_neg_cancel]

theorem reduced_diff (n : ℕ) (z : Left k R N I 1 n ⊗[k] ModuleQuot R M I n) :
    reduced k I p n (finiteDiff k R N M I 0 n z) = 0 := by
  have hs : Function.Surjective
      (reduceTwo (quotientArrow k R N I n) (quotientArrow k R M I n) 1) :=
    TensorProduct.map_surjective (reduction_surj k R N I 1 n) (moduleMk_surj k R M I n)
  obtain ⟨a,rfl⟩ := hs z
  rw [finiteDiff,← diff_natural (quotientArrow k R N I n) (quotientArrow k R M I n) rfl,
    reduce_natural,linear_diff,map_zero]

#print axioms fiber
#print axioms reduced_tmul
#print axioms reduce_natural
#print axioms reduced_down
#print axioms linear_diff
#print axioms reduced_diff
end HigherReconstruction.PCTensor.Pairing

