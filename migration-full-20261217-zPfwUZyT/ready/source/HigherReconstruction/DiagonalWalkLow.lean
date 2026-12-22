import HigherReconstruction.DiagonalWalkRecursion
import HigherReconstruction.DiagonalGraphJet
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


namespace Walk
variable {p q r s n : ℤ} {x y z d u₀ v₀ : S} {A : L.Embedding M}
set_option maxHeartbeats 1100000


theorem rhs_empty (f : TermsAt L r) (h : 0+r+1=n) : rhs f (.nil x) h = 0 := by
  rw [rhs,front_nil,scan_nil,zero_add]

def head (f : TermsAt L 0) (x : S) := f (.nil x) (n:=0) rfl

def first (f : TermsAt L 0) (a : (L.hom x y).X p) : (L.hom x y).X (p-1) :=
  f (cons a (.nil x)) (by rw [deg_cons,deg_nil]; omega)

theorem rhs_one (f : TermsAt L 0) (a : (L.hom x y).X p)
    (h : p-1+0+0+1=p) :
    rhs f (cons a (.nil x)) h =
    L.m (add_zero p) a (head f x) - L.m (zero_add p) (head f y) a -
      f (cons ((L.hom x y).d p a) (.nil x)) (n:=p) (by rw [deg_cons,deg_nil];omega) := by
  rw [rhs,front_cons,scan_cons,following_nil,scan_nil,inside,finalFace,Slot]
  simp only [deg_nil,add_zero,zero_mul,twist,if_pos,Int.zero_emod]
  unfold head
  rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc,add_comm (-_)]
  rfl

theorem empty_closed {f : TermsAt L 0} (hf : Closed f) (x : S) :
    (L.hom x x).d 0 (head f x) = 0 :=
  (hf (.nil x) rfl).trans (rhs_empty _ _)

#print axioms rhs_empty
#print axioms rhs_one
#print axioms empty_closed
end Walk
end Table
end HigherReconstruction.PointRecovery.Morita
end
