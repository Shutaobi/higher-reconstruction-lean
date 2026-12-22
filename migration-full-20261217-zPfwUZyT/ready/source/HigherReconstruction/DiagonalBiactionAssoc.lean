import HigherReconstruction.DiagonalBiactionLift

/-! # Associativity with the opposite interchange sign -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open DiagonalRight DiagonalTower DiagonalTensor DiagonalDGA DiagonalWeights
open FormalDiagonalHessian
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I] {p q n t : ℤ}
namespace Biaction
variable {A : DiagonalDGA.Algebra.{u,max u v} k} {D : Cochain.{u,max u v} k} (M : Biaction A D)

theorem left_reindex {r s : ℤ} (e : p+q=n) (d : n+r=t) (f : q+r=s)
    (x : A.c.X p) (y : A.c.X q) (z : D.X r) :
    M.left d (A.m e x y) z = M.left (show p+s=t by omega) x (M.left f y z) := by
  subst s
  exact M.assocLeft e d x y z

theorem operation_sign (i : Place p) (j : Place q) (n : ℤ) :
    (j.q*(n+p+j.p)+i.q*(n+i.p))%2 =
      (i.q*q+(j.q+i.q)*(n+(i.p+j.p)))%2 := by
  have step (a b c d : ℤ) :
      a*(c+d)+(d+a)*(n+(b+c)) = d*(n+(b+a)+c)+a*(n+b)+(a*c)*2 := by ring
  have h := step i.q i.p j.p j.q
  rw [i.sum,j.sum] at h
  rw [h,
    Int.add_mul_emod_self_right]

set_option maxHeartbeats 700000 in
theorem operation_assoc_cell (i : Place p) (j : Place q) (x : A.c.X i.p) (y : A.c.X i.q)
    (z : A.c.X j.p) (w : A.c.X j.q) (v : D.X n) :
    M.operation rfl (pure A.c A.c j z w) (M.operation rfl (pure A.c A.c i x y) v) =
      M.operation (add_assoc n p q).symm
        (Envelope.absoluteMul A rfl (pure A.c A.c i x y) (pure A.c A.c j z w)) v := by
  rw [operation_pure,operation_pure,twist_outer,twist_map,M.commute,M.assocRight,
    Envelope.absoluteMul_simple,twist_outer,
    operation_reindex _ _ (placeProd rfl i j) (show n+(i.p+j.p)=n+i.p+j.p by omega),
    ← twist_sum,← twist_sum]
  apply twist_same
  · change (j.q*(n+p+j.p)+i.q*(n+i.p))%2 = (i.q*q+(j.q+i.q)*(n+i.p+j.p))%2
    rw [add_assoc n i.p j.p]
    exact operation_sign i j n
  exact (M.left_reindex rfl
    (show j.q+i.q+(n+i.p+j.p)=n+p+q by have := i.sum;have := j.sum;omega)
    (show i.q+(n+i.p+j.p)=n+p+j.p by have := i.sum;omega)
    w y (M.right (show n+(i.p+j.p)=n+i.p+j.p by omega) v (A.m rfl x z))).symm

set_option maxHeartbeats 640000 in
theorem operation_assoc (g : (total A.c A.c).X p) (f : (total A.c A.c).X q) (v : D.X n) :
    M.operation rfl f (M.operation rfl g v) =
      M.operation (add_assoc n p q).symm (Envelope.absoluteMul A rfl g f) v := by
  induction g using induction_space A.c A.c with
  | zero => simp
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | basic i x y =>
    induction f using induction_space A.c A.c with
    | zero => simp
    | add z w hz hw => simp only [map_add,LinearMap.add_apply,hz,hw]
    | basic j z w => exact M.operation_assoc_cell i j x y z w v

#print axioms operation_assoc_cell
#print axioms operation_assoc
end Biaction
end
end HigherReconstruction.DiagonalOrdinary
