import HigherReconstruction.PCBarComplex
import HigherReconstruction.PCFreeBar

/-!
# Applying the actual algebraic tensor to the comparison of resolutions

The comparison is completion in each index, commutes with the bar
augmentation to N, and its cone stays acyclic after ordinary tensoring
with an arbitrary module (even without finiteness of the coefficient
module). Finite presentation enters later, when that latter tensor is
identified with the completed two-sided bar.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.CompletedBarSplitCoordinates
open scoped TensorProduct
universe u
variable (k R N M : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
variable (I : Ideal R)

open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
variable [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
  [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)]
  [IsAdicComplete I R]

attribute [local instance] lastModule scalarOrdinary scalarCompleted finiteLabels


abbrev Closed (q : ℕ) : Type u := Complete k R N I (q+1)

def reduceFree (q : ℕ) : FreeBar k R N q →ₗ[R] Closed k R N I q where
  toFun x := CompletedBarAdicTower.compare k R N I (q+1) (swap k R N q x)
  map_add' _ _ := by simp only [map_add]
  map_smul' r x := by rw [swap_scalar,compare_right];rfl

def resMap : ChainMap (R:=R) (FreeBar k R N) (Closed k R N I)
    (freeD k R N) (positiveDifferential k R N I) where
  f := reduceFree k R N I
  comm q x := by
    change CompletedBarAdicTower.compare k R N I (q+1) (swap k R N q (freeD k R N q x)) = _
    rw [swap_freeD]
    exact compare_d k R N I (q+1) (swap k R N (q+1) x)

abbrev ordinaryTensor (q : ℕ) := FreeBar k R N q ⊗[R] M
abbrev afterTensor := tensorMap (R:=R) (resMap k R N I) M

section Augmented
variable [IsAdicComplete I N]

theorem exact_closed :
    AugmentedExact (R:=R) (Closed k R N I) (positiveDifferential k R N I) (positiveAugmentation k R N I) where
  onto := completedAug_onto k R N I
  zeroth := positiveAugmentation_exact k R N I
  steps q := (adicTower k R N I).limit_exact_pair (q+1)

theorem same_augmentation (x : FreeBar k R N 0) :
    positiveAugmentation k R N I ((resMap k R N I).f 0 x) = freeAug k R N x :=
  compare_augmentation_square k R N I (swap k R N 0 x)

omit [Module k M] [IsScalarTower k R M] in
theorem cone_tensor [IsNoetherianRing R] :
    Acyclic (Cone (ordinaryTensor k R N M) (OverR k R N M I)) (coneD (afterTensor k R N M I)) :=
  tensor_map_cone_acyclic (resMap k R N I) M (free_exact k R N) (exact_closed k R N I)
    (same_augmentation k R N I) (free_flat k R N) (positiveFlat k R N I)
end Augmented

variable [IsAdicComplete I M] [Module.FinitePresentation R M]

theorem induced_comparison (q : ℕ) (x : ordinaryTensor k R N M q) :
    ordinaryTwo k R N M I q ((afterTensor k R N M I).f q x) =
      completeTwo k R N M I q (cancel k R N M q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul a m =>
    induction a using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul,map_zero]
    | add _ _ hx hy => simp only [TensorProduct.add_tmul,map_add,hx,hy]
    | tmul r z =>
      apply Subtype.ext;funext n
      rw [cancel_tmul,completeTwo_eval]
      exact ordinaryTwo_compare k R N M I q n z r m

#print axioms resMap
#print axioms exact_closed
#print axioms same_augmentation
#print axioms cone_tensor
#print axioms induced_comparison
end HigherReconstruction.PCTensor.Bar

