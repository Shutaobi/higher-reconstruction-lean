import HigherReconstruction.PCTwoFaces
import HigherReconstruction.PCBarHomeomorph

/-!
# The two-sided bar comparison is a chain map

Both top and bottom use the actual signed face formula; the lower map
acts componentwise in the discrete jet inverse limit. The comparison
is completion of each coefficient, not a differential transported by
a non-canonical basis change.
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

def finiteDiff (q n : ℕ) : Left k R N I (q+1) n ⊗[k] ModuleQuot R M I n →ₗ[k]
    Left k R N I q n ⊗[k] ModuleQuot R M I n :=
  diff k (RingQuot R I n) (ModuleQuot R N I n) (ModuleQuot R M I n) q

def diffLimit (q : ℕ) : TwoLimit k R N M I (q+1) →ₗ[k] TwoLimit k R N M I q where
  toFun x := ⟨fun n => finiteDiff k R N M I q n (x.val n),by
    intro n
    have h := diff_natural (CompletedBarAdicTower.down k R N I (Nat.le_succ n))
      (CompletedBarAdicTower.down k R M I (Nat.le_succ n))
      rfl q (x.val (n+1))
    exact h.trans (congrArg (finiteDiff k R N M I q n) (x.property n))⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (finiteDiff k R N M I q n) _ _)
  map_smul' c x := Subtype.ext (funext fun n => map_smul (finiteDiff k R N M I q n) c _)

theorem diffLimit_eval (q n : ℕ) (x : TwoLimit k R N M I (q+1)) :
    (diffLimit k R N M I q x).val n = finiteDiff k R N M I q n (x.val n) := rfl

theorem diffLimit_continuous (q : ℕ) :
    @Continuous _ _ (levelTop k R N M I (q+1)) (levelTop k R N M I q)
      (diffLimit k R N M I q) :=
  point_factor _ _ _ (fun n => ⟨n,finiteDiff k R N M I q n,fun _ => rfl⟩)

theorem diffLimit_sq (q : ℕ) (x : TwoLimit k R N M I (q+2)) :
    diffLimit k R N M I q (diffLimit k R N M I (q+1) x) = 0 :=
  Subtype.ext (funext fun n => diff_sq k (RingQuot R I n) (ModuleQuot R N I n)
    (ModuleQuot R M I n) q (x.val n))

def completeTwo (q : ℕ) : Two k R N M q →ₗ[k] TwoLimit k R N M I q :=
  (twoEquiv k R N M I q).toLinearMap.comp
    ((canonical (leftChart k R N I q).basis (moduleChart k R M I).basis).comp
      ((CompletedBarAdicTower.compare k R N I q).rTensor M))

theorem completeTwo_eval (q n : ℕ) (x : Two k R N M q) :
    (completeTwo k R N M I q x).val n =
      reduceTwo (quotientArrow k R N I n) (quotientArrow k R M I n) q x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]; rfl
  | add _ _ hx hy =>
    rw [map_add,map_add]
    exact (congrArg₂ (· + ·) hx hy)
  | tmul x m =>
    exact twoEquiv_tmul k R N M I q n (CompletedBarAdicTower.compare k R N I q x) m

theorem completeTwo_diff (q : ℕ) (x : Two k R N M (q+1)) :
    completeTwo k R N M I q (diff k R N M q x) =
      diffLimit k R N M I q (completeTwo k R N M I (q+1) x) := by
  apply Subtype.ext; funext n
  rw [diffLimit_eval,completeTwo_eval,completeTwo_eval]
  exact diff_natural (quotientArrow k R N I n) (quotientArrow k R M I n) rfl q x

variable [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
  [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)]
  [IsAdicComplete I R]

attribute [local instance] lastModule scalarOrdinary scalarCompleted finiteLabels

variable [IsAdicComplete I M] [Module.FinitePresentation R M]

theorem tensor_diff (q : ℕ) (z : OverR k R N M I (q+1)) :
    diffLimit k R N M I q (ordinaryTwo k R N M I (q+1) z) =
      ordinaryTwo k R N M I q ((positiveDifferential k R N I q).rTensor M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul x m =>
    apply Subtype.ext
    funext n
    rw [diffLimit_eval,ordinaryTwo_tmul,LinearMap.rTensor_tmul,ordinaryTwo_tmul]
    exact diff_collapse k (RingQuot R I n) (ModuleQuot R N I n) (ModuleQuot R M I n)
      q (moduleMk k R M I n m) (x.val n)

#print axioms diffLimit_continuous
#print axioms diffLimit_sq
#print axioms completeTwo_eval
#print axioms completeTwo_diff
#print axioms tensor_diff
end HigherReconstruction.PCTensor.Bar

