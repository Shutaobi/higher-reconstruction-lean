import HigherReconstruction.DiagonalBiaction

/-! # Extending the Koszul-signed bimodule action to the algebraic tensor -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open DiagonalRight DiagonalTower DiagonalTensor DiagonalDGA DiagonalWeights
open FormalDiagonalHessian
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I] {p q n t : ℤ}
namespace Biaction
variable {A : DiagonalDGA.Algebra.{u,max u v} k} {D : Cochain.{u,max u v} k} (M : Biaction A D)

def cell (e : n+q=t) (i : Place q) :
    A.c.X i.p →ₗ[k] A.c.X i.q →ₗ[k] (D.X n →ₗ[k] D.X t) :=
  ((LinearMap.llcomp k (D.X n) (D.X (n+i.p)) (D.X t)).compl₁₂
    (M.left (show i.q+(n+i.p)=t by have := i.sum; omega)) (M.right rfl).flip).flip

def operation (e : n+q=t) : (total A.c A.c).X q →ₗ[k] D.X n →ₗ[k] D.X t :=
  DiagonalTensor.lift A.c A.c fun i => twist (i.q*(n+i.p)) (M.cell e i)

theorem operation_pure (e : n+q=t) (i : Place q) (x : A.c.X i.p) (y : A.c.X i.q) (v : D.X n) :
    M.operation e (pure A.c A.c i x y) v = twist (i.q*(n+i.p))
      (M.left (show i.q+(n+i.p)=t by have := i.sum; omega) y (M.right rfl v x)) := by
  have h := lift_pure A.c A.c (E := D.X n →ₗ[k] D.X t)
    (fun a => twist (a.q*(n+a.p)) (M.cell e a)) i x y
  exact (DFunLike.congr_fun h v).trans (by unfold twist; split <;> rfl)

theorem operation_reindex {r : ℤ} (e : n+q=t) (i : Place q) (d : n+i.p=r)
    (x : A.c.X i.p) (y : A.c.X i.q) (v : D.X n) :
    M.operation e (pure A.c A.c i x y) v = twist (i.q*r)
      (M.left (show i.q+r=t by have := i.sum; omega) y (M.right d v x)) := by
  subst r
  exact M.operation_pure e i x y v

theorem operation_unit (v : D.X n) : M.operation (add_zero n) (Envelope.unit A) v = v := by
  rw [Envelope.unit,operation_reindex _ _ _ (add_zero n)]
  change twist (0*n) (M.left (zero_add n) A.u (M.right (add_zero n) v A.u)) = v
  rw [(M.unit v).2,(M.unit v).1,zero_mul]
  rfl

#print axioms operation_pure
#print axioms operation_unit
end Biaction
end
end HigherReconstruction.DiagonalOrdinary
