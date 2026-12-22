import HigherReconstruction.DiagonalTensorDGA

/-!
# Signed enveloping multiplication for a smaller dg algebra
This formula is independent of the embedding. In the next step the
algebra laws are checked via an injective comparison.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open DiagonalRight DiagonalTower DiagonalTensor DiagonalDGA DiagonalWeights
open FormalDiagonalHessian
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
variable {b : I → P k I} {p q n : ℤ}

namespace Envelope
variable (A : DiagonalDGA.Algebra.{u,max u w} k)
variable (e : p+q=n) (i : Place p) (j : Place q)

abbrev absolute := total A.c A.c

abbrev simple {n : ℤ} (i : Place n) := pure A.c A.c i

theorem ext_simple {T : Type*} [AddCommGroup T] [Module k T]
    {f g : (absolute A).X n →ₗ[k] T}
    (h : ∀ (a : Place n) x y, f (simple A a x y) = g (simple A a x y)) :
    f = g := by
  apply LinearMap.ext
  intro x
  induction x using induction_space A.c A.c with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | basic => exact h _ _ _

def firstFixed (x : A.c.X i.p) (y : A.c.X i.q) :
    (absolute A).X q →ₗ[k] (absolute A).X n :=
  DiagonalTensor.lift A.c A.c fun j =>
    (simple A (placeProd e i j)).compl₁₂
      (A.m (p := i.p) (q := j.p) rfl x)
      ((A.m (p := j.q) (q := i.q) rfl).flip y)

theorem firstFixed_simple (x : A.c.X i.p) (y : A.c.X i.q)
    (z : A.c.X j.p) (w : A.c.X j.q) :
    firstFixed A e i x y (simple A j z w) =
      simple A (placeProd e i j) (A.m rfl x z) (A.m rfl w y) := by
  exact lift_pure A.c A.c (E := (absolute A).X n)
    (fun a => (simple A (placeProd e i a)).compl₁₂
      (A.m (p := i.p) (q := a.p) rfl x)
      ((A.m (p := a.q) (q := i.q) rfl).flip y)) j z w

set_option maxHeartbeats 480000 in
def actionCell :
    A.c.X i.p →ₗ[k] A.c.X i.q →ₗ[k]
      ((absolute A).X q →ₗ[k] (absolute A).X n) where
  toFun x := {
    toFun y := firstFixed A e i x y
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
    change firstFixed A e i (x+z) y = firstFixed A e i x y + firstFixed A e i z y
    apply ext_simple
    intro j u v
    simp only [firstFixed_simple,LinearMap.add_apply,map_add]
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    change firstFixed A e i (a • x) y = a • firstFixed A e i x y
    apply ext_simple
    intro j u v
    simp only [firstFixed_simple,LinearMap.smul_apply,map_smul]

def absoluteMul :
    (absolute A).X p →ₗ[k] (absolute A).X q →ₗ[k] (absolute A).X n :=
  DiagonalTensor.lift A.c A.c fun i => twist (i.q*q) (actionCell A e i)

theorem cell_lift {V W : Type (max u w)} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (a : ∀ i : Place p,
      A.c.X i.p →ₗ[k] A.c.X i.q →ₗ[k] (V →ₗ[k] W))
    (q : ℤ) (x : A.c.X i.p) (y : A.c.X i.q) (z : V) :
    (DiagonalTensor.lift A.c A.c (fun l => twist (l.q*q) (a l)) (simple A i x y)) z =
      twist (i.q*q) (a i x y z) := by
  have h := lift_pure A.c A.c (E:=V →ₗ[k] W) (fun l => twist (l.q*q) (a l)) i x y
  exact (DFunLike.congr_fun h z).trans (by unfold twist;split <;> rfl)

theorem absoluteMul_simple (x : A.c.X i.p) (y : A.c.X i.q)
    (z : A.c.X j.p) (w : A.c.X j.q) :
    absoluteMul A e (simple A i x y) (simple A j z w) = twist (i.q*q)
      (simple A (placeProd e i j) (A.m rfl x z) (A.m rfl w y)) := by
  exact (cell_lift A i (actionCell A e) q x y (simple A j z w)).trans
    (congrArg (twist (i.q*q)) (firstFixed_simple A e i j x y z w))

#print axioms absoluteMul_simple
end Envelope
end
end HigherReconstruction.DiagonalOrdinary
