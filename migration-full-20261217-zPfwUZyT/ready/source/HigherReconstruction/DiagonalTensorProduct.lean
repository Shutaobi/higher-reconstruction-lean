import HigherReconstruction.DiagonalOrdinaryProduct
import HigherReconstruction.DiagonalTensorActions

/-!
# Absolute enveloping multiplication on the algebraic tensor

The tensor crossing and graded-opposite sign combine into (-1)^(q·m)
for first right degree q and second total degree m. This operation is
constructed on the source independently of its action on Y.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
open DiagonalTensor
variable (b : I → P k I) {p q n : ℤ}
variable (e : p+q=n) (i : Place p) (j : Place q)

def placeProd : Place n := ⟨i.p+j.p,j.q+i.q,by have := i.sum; have := j.sum; omega⟩

abbrev simple {n : ℤ} (i : Place n) := pure (ordinaryK b) (ordinaryK b) i

theorem ext_simple {T : Type*} [AddCommGroup T] [Module k T]
    {f g : (absolute b).X n →ₗ[k] T}
    (h : ∀ (a : Place n) x y, f (simple b a x y) = g (simple b a x y)) :
    f = g := by
  apply LinearMap.ext
  intro x
  induction x using induction_space (ordinaryK b) (ordinaryK b) with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | basic => exact h _ _ _

def firstFixed (x : (ordinaryK b).X i.p) (y : (ordinaryK b).X i.q) :
    (absolute b).X q →ₗ[k] (absolute b).X n :=
  DiagonalTensor.lift (ordinaryK b) (ordinaryK b) fun j =>
    (simple b (placeProd e i j)).compl₁₂
      (ordinaryMul b (p := i.p) (q := j.p) rfl x)
      ((ordinaryMul b (p := j.q) (q := i.q) rfl).flip y)

theorem firstFixed_simple (x : (ordinaryK b).X i.p) (y : (ordinaryK b).X i.q)
    (z : (ordinaryK b).X j.p) (w : (ordinaryK b).X j.q) :
    firstFixed b e i x y (simple b j z w) =
      simple b (placeProd e i j) (ordinaryMul b rfl x z) (ordinaryMul b rfl w y) := by
  exact lift_pure (ordinaryK b) (ordinaryK b) (E := (absolute b).X n)
    (fun a => (simple b (placeProd e i a)).compl₁₂
      (ordinaryMul b (p := i.p) (q := a.p) rfl x)
      ((ordinaryMul b (p := a.q) (q := i.q) rfl).flip y)) j z w

set_option maxHeartbeats 480000 in
def actionCell :
    (ordinaryK b).X i.p →ₗ[k] (ordinaryK b).X i.q →ₗ[k]
      ((absolute b).X q →ₗ[k] (absolute b).X n) where
  toFun x := {
    toFun y := firstFixed b e i x y
    map_add' y z := by
      apply ext_simple
      intro j u v
      rw [firstFixed_simple,LinearMap.add_apply,firstFixed_simple,firstFixed_simple,map_add,map_add]
    map_smul' a y := by
      apply ext_simple
      intro j u v
      simp only [firstFixed_simple,LinearMap.smul_apply,map_smul,RingHom.id_apply] }
  map_add' x z := by
    apply LinearMap.ext
    intro y
    change firstFixed b e i (x+z) y = firstFixed b e i x y + firstFixed b e i z y
    apply ext_simple
    intro j u v
    simp only [firstFixed_simple,LinearMap.add_apply,map_add]
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    change firstFixed b e i (a • x) y = a • firstFixed b e i x y
    apply ext_simple
    intro j u v
    simp only [firstFixed_simple,LinearMap.smul_apply,map_smul]

def absoluteMul :
    (absolute b).X p →ₗ[k] (absolute b).X q →ₗ[k] (absolute b).X n :=
  DiagonalTensor.lift (ordinaryK b) (ordinaryK b) fun i => twist (i.q*q) (actionCell b e i)

theorem absoluteMul_simple (x : (ordinaryK b).X i.p) (y : (ordinaryK b).X i.q)
    (z : (ordinaryK b).X j.p) (w : (ordinaryK b).X j.q) :
    absoluteMul b e (simple b i x y) (simple b j z w) = twist (i.q*q)
      (simple b (placeProd e i j) (ordinaryMul b rfl x z) (ordinaryMul b rfl w y)) := by
  refine (DFunLike.congr_fun (lift_pure (ordinaryK b) (ordinaryK b)
    (E := (absolute b).X q →ₗ[k] (absolute b).X n)
    (fun a => twist (a.q*q) (actionCell b e a)) i x y) (simple b j z w)).trans ?_
  rw [← firstFixed_simple]
  unfold twist
  split <;> rfl

def base : Place 0 := ⟨0,0,rfl⟩

def absoluteUnit : (absolute b).X 0 := simple b base (unitB b) (unitB b)

def absoluteSource : Source.{u,max u v,0} k where
  Obj := Unit
  arrows _ _ := absolute b
  unit _ := absoluteUnit b
  mul _ _ x y := absoluteMul b rfl x y

#print axioms absoluteMul_simple
#print axioms absoluteSource
end
end HigherReconstruction.DiagonalOrdinary
