import HigherReconstruction.PCTwoFaces
import HigherReconstruction.CompletedBarAugmentedCone
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The ordinary one-sided bar resolution, as an R-linear augmented complex

Swap the final R to the front ONLY to use the standard module structure
on R ⊗_k T. The differential and the augmentation are the actual signed
bar faces after this swap. The terms have explicit base-changed bases.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.PCTensor.Faces
open scoped TensorProduct
universe u
variable (k R N M : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
local notation "T" => Term k R N

abbrev FreeBar (q : ℕ) := R ⊗[k] T q
def swap (q : ℕ) : FreeBar k R N q ≃ₗ[k] T (q+1) := TensorProduct.comm k _ _

omit [Module R N] [IsScalarTower k R N] in
theorem free_flat (q : ℕ) : Module.Flat R (FreeBar k R N q) := by
  letI : Module.Free R (FreeBar k R N q) :=
    Module.Free.of_basis ((Module.Free.chooseBasis k (T q)).baseChange R)
  infer_instance

theorem swap_scalar (q : ℕ) (r : R) (x : FreeBar k R N q) :
    swap k R N q (r • x) = rightAct k R N (q+1) (swap k R N q x) r := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [smul_add,map_add,hx,hy,map_add,rightAct_add]
  | tmul s x =>
    change x ⊗ₜ[k] (r*s) = rightAct k R N (q+1) (x ⊗ₜ[k] s) r
    rw [rightAct_succ,mul_comm]

def freeD (q : ℕ) : FreeBar k R N (q+1) →ₗ[R] FreeBar k R N q where
  toFun x := (swap k R N q).symm (D k R N (q+1) (swap k R N (q+1) x))
  map_add' _ _ := by simp only [map_add]
  map_smul' r x := by
    apply (swap k R N q).injective
    rw [LinearEquiv.apply_symm_apply,swap_scalar,D_rightAct,RingHom.id_apply,
      swap_scalar,LinearEquiv.apply_symm_apply]

theorem swap_freeD (q : ℕ) (x : FreeBar k R N (q+1)) :
    swap k R N q (freeD k R N q x) = D k R N (q+1) (swap k R N (q+1) x) :=
  (swap k R N q).apply_symm_apply _

def freeAug : FreeBar k R N 0 →ₗ[R] N where
  toFun x := D k R N 0 (swap k R N 0 x)
  map_add' _ _ := by simp only [map_add]
  map_smul' r x := by rw [swap_scalar,D_rightAct,rightAct_zero];rfl

theorem free_exact : AugmentedExact (FreeBar k R N) (freeD k R N) (freeAug k R N) where
  onto := (augmentation_onto k R N).comp (swap k R N 0).surjective
  zeroth := by
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (exact_pair k R N 0 (swap k R N 0 x)).mp hx
      refine ⟨(swap k R N 1).symm y,(swap k R N 0).injective ?_⟩
      rw [swap_freeD,LinearEquiv.apply_symm_apply,hy]
    · rintro ⟨y,rfl⟩
      change D k R N 0 (swap k R N 0 (freeD k R N 0 y)) = 0
      rw [swap_freeD,D_sq]
  steps q := by
    intro x
    constructor
    · intro hx
      have hd := swap_freeD k R N q x
      rw [hx,map_zero] at hd
      obtain ⟨y,hy⟩ := (exact_pair k R N (q+1) (swap k R N (q+1) x)).mp hd.symm
      refine ⟨(swap k R N (q+2)).symm y,(swap k R N (q+1)).injective ?_⟩
      rw [swap_freeD,LinearEquiv.apply_symm_apply,hy]
    · rintro ⟨y,rfl⟩
      apply (swap k R N q).injective
      rw [swap_freeD,swap_freeD,D_sq,map_zero]

/-- Move the last ordinary R coefficient into M; inverse appends the unit. -/
def cancel (q : ℕ) : FreeBar k R N q ⊗[R] M ≃ₗ[k] Two k R N M q :=
  ((TensorProduct.comm R _ _ ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange k R R M (T q)).restrictScalars k) ≪≫ₗ
      TensorProduct.comm k _ _

omit [Module R N] [IsScalarTower k R N] in
theorem cancel_tmul (q : ℕ) (x : T q) (r : R) (m : M) :
    cancel k R N M q ((r ⊗ₜ[k] x) ⊗ₜ[R] m) = x ⊗ₜ[k] (r • m) := rfl

omit [Module R N] [IsScalarTower k R N] in
theorem cancel_all (q : ℕ) (x : FreeBar k R N q) (m : M) :
    cancel k R N M q (x ⊗ₜ[R] m) = collapse k R N M q m (swap k R N q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => simp only [TensorProduct.add_tmul,map_add,hx,hy]
  | tmul r x => exact cancel_tmul k R N M q x r m

theorem cancel_chain (q : ℕ) (z : FreeBar k R N (q+1) ⊗[R] M) :
    diff k R N M q (cancel k R N M (q+1) z) =
      cancel k R N M q ((freeD k R N q).rTensor M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul x m => rw [cancel_all,diff_collapse,LinearMap.rTensor_tmul,cancel_all,swap_freeD]

#print axioms free_flat
#print axioms free_exact
#print axioms cancel
#print axioms cancel_chain
end HigherReconstruction.PCTensor.Bar

