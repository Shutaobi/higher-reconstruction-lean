import HigherReconstruction.PDMultiplicative

/-!
# The distinguished h, its degree and dh=e

The element is the actual pairing e⊗e in the weight-one slot.
No formal generator is postulated.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open Pieces.Products
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {A : Discrete k V} {B : Discrete k W}

namespace Closed
variable (x : Closed A) (y : Closed B)

def pull (f : Arrow B A) : Closed B where
  e := f.pc.f x.e
  grade := f.pc.graded x.grade
  cycle := by rw [←f.pc.comm,x.cycle,map_zero]

theorem pair_degree : pairing x.e y.e ∈ (A.join B).pc.C (-1) := by
  have h : x.e ∈ A.appendH.pc.C (-1) := by
    intro m ne v hv
    exact x.grade (m+1) (by omega) v hv
  exact pair_grade (i:=-1) (j:=0) h y.grade

theorem pair_cycle : (A.join B).pc.d (pairing x.e y.e) = 0 := by
  apply TensorProduct.ext';intro a b
  change pairing x.e y.e ((A.join B).d (a⊗ₜ[k]b)) = 0
  rw [Discrete.join_d,map_sub,pairing_apply,pairing_apply,x.d_eq,y.d_eq,zero_mul,mul_zero,sub_zero]

end Closed

namespace Pointed
variable (D : Pointed A)

def eL : Closed D.l.U.data := D.a.pull D.l.inc
def eR : Closed D.r.U.data := D.a.pull D.r.inc

theorem lifted_eL : D.l.lift D.eL.e = D.e := (D.project_l _).trans D.ee
theorem lifted_eR : D.r.lift D.eR.e = D.e := (D.project_r _).trans D.ee

def hWord : D.corners.pieces.At 1 := pairing D.eL.e D.eR.e

def h : D.corners.pieces.Total := put 1 D.hWord

def eWord : D.corners.pieces.Total := put 0 D.e

theorem h_grade : D.h ∈ D.bar.C (-1) :=
  Pieces.single_grade (P:=D.corners.pieces) 1 (D.eL.pair_degree D.eR)

theorem h_face : D.cuts.faces.δ 0 D.hWord = D.e := by
  change transpose (Edge.insert D.cuts.d).e (pairing D.eL.e D.eR.e) = D.e
  rw [Edge.insert_homogeneous D.cuts.d D.eL.grade,D.prod_d,D.lifted_eL,D.lifted_eR,D.ee]
  simp [Discrete.parity]

theorem h_cycle : (D.corners.pieces.term 1).d D.hWord = 0 := D.eL.pair_cycle D.eR

theorem dh : D.bar.d D.h = D.eWord := by
  funext i
  change D.cuts.faces.d (put 1 D.hWord) i = put 0 D.e i
  rw [Pieces.Faces.d_apply]
  match i with
  | 0 =>
    rw [put_other _ _ (by decide),put_apply,put_apply,map_zero,zero_add,D.h_face]
  | 1 =>
    rw [put_apply,put_other 1 _ (by decide),put_other 0 _ (by decide),map_zero,D.h_cycle,add_zero]
  | n+2 =>
    rw [put_other 1 (n+2) (by omega),put_other 1 (n+2+1) (by omega),
      put_other 0 (n+2) (by omega),map_zero,map_zero,add_zero]

#print axioms h_grade
#print axioms dh
end Pointed
end HigherReconstruction.PCDual
