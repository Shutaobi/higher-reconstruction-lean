import HigherReconstruction.DiagonalBiactionLift

/-! # The Leibniz rule for the signed enveloping action -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open DiagonalRight DiagonalTower DiagonalTensor DiagonalDGA DiagonalWeights
open FormalDiagonalHessian
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I] {p q n t : ℤ}
namespace Biaction
variable {A : DiagonalDGA.Algebra.{u,max u v} k} {D : Cochain.{u,max u v} k} (M : Biaction A D)

set_option maxHeartbeats 800000 in
theorem operation_leibniz_cell (i : Place q) (x : A.c.X i.p) (y : A.c.X i.q) (v : D.X n) :
    D.d (n+q) (M.operation rfl (pure A.c A.c i x y) v) =
      M.operation (show n+1+q=n+q+1 by omega) (pure A.c A.c i x y) (D.d n v) +
      twist n (M.operation (show n+(q+1)=n+q+1 by omega)
        (diff A.c A.c q (pure A.c A.c i x y)) v) := by
  rw [operation_pure,twist_map,M.leibnizLeft,M.leibnizRight,diff_pure,
    operation_reindex _ _ i (show n+1+i.p=n+i.p+1 by omega),
    map_add,map_add,LinearMap.add_apply,twist_outer,
    operation_reindex _ _ i.l (show n+i.l.p=n+i.p+1 by simp only [Place.l];omega),
    operation_pure _ _ i.r]
  simp only [Place.l,Place.r,twist_map,twist_plus,← twist_sum]
  rw [add_comm (_ : D.X (n+q+1)) _,add_assoc (_ : D.X (n+q+1)) _ _]
  apply congrArg₂ (· + ·)
  · apply twist_same _ rfl
    congr 1
    ring
  · apply congrArg₂ (· + ·)
    · apply twist_same _ rfl
      congr 1
      ring
    · apply twist_same _ rfl
      rw [show n+(i.p+(i.q+1)*(n+i.p))=i.q*(n+i.p)+(n+i.p)*2 by ring,
        Int.add_mul_emod_self_right]

theorem operation_leibniz (f : (total A.c A.c).X q) (v : D.X n) :
    D.d (n+q) (M.operation rfl f v) =
      M.operation (show n+1+q=n+q+1 by omega) f (D.d n v) +
      twist n (M.operation (show n+(q+1)=n+q+1 by omega) ((total A.c A.c).d q f) v) := by
  induction f using induction_space A.c A.c with
  | zero => simp [twist]
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,twist_plus,hx,hy];abel
  | basic i x y => exact M.operation_leibniz_cell i x y v

#print axioms operation_leibniz_cell
#print axioms operation_leibniz
end Biaction
end
end HigherReconstruction.DiagonalOrdinary
