import HigherReconstruction.HHAngularCFScaleInv

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration


namespace Unsuspend
variable {S : Type} (g : S → ℤ)

/- CF A.3: s has degree one and is tensored in the original order.
The input grading g here is the grading on A[1], not on A. -/

def twist : List S → ℤ
  | [] => 0
  | x::r => g x * r.length + twist r

theorem suspend_step (d : Fin (n+1) → ℤ) :
    CF.suspend d = (d 0 - 1)*n + CF.suspend (fun i : Fin n => d i.succ) := by
  rw [CF.suspend,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ,Fin.not_lt_zero,if_false,zero_add,if_pos (Fin.succ_pos _),
    Fin.succ_lt_succ_iff,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,CF.suspend]
  rw [mul_comm]

theorem from_fin (x : Fin n → S) :
    twist g (List.ofFn x) = CF.suspend (fun i => g (x i)+1) := by
  induction n with
  | zero => simp [twist,CF.suspend]
  | succ n ih =>
    rw [List.ofFn_succ,twist,List.length_ofFn,suspend_step,add_sub_cancel_right,ih]

theorem from_list (x : List S) :
    twist g x = CF.suspend (fun i => g (x.get i)+1) := by
  simpa only [List.ofFn_get] using from_fin g x.get

theorem join (l r : List S) :
    twist g (l++r) = twist g l + twist g r + degree g l * r.length := by
  induction l with
  | nil => simp [twist,degree]
  | cons x l ih =>
    rw [List.cons_append,twist,twist,ih,List.length_append,Nat.cast_add]
    simp only [degree,List.map_cons,List.sum_cons]
    ring

def internal (q : ℤ) (m : ℕ) := q - m + 1

def bullet (q : ℤ) (l y r : List S) : ℤ :=
  q * ((l.length:ℤ) + r.length) + ((y.length:ℤ)-1)*l.length +
  internal q y.length * (degree g l + l.length)

/-- The intrinsic degree of the inside output is read from its actual
support. The exponent discrepancy is exactly even, including y=[].
The three RHS summands encode CF (6) plus the tensor crossing. -/
theorem passage (q : ℤ) (l y r : List S) (x : S) (e : g x = degree g y + q) :
    twist g (l++(y++r)) + bullet g q l y r =
      q * degree g l + twist g y + twist g (l++(x::r)) + 2 * q * l.length := by
  rw [join,join,join,twist,e,List.length_append,List.length_cons,Nat.cast_add,Nat.cast_succ]
  unfold bullet internal
  ring

theorem parity (q : ℤ) (l y r : List S) (x : S) (e : g x = degree g y + q) :
    koszulSign k (twist g (l++(y++r))) * koszulSign k (bullet g q l y r) =
      koszulSign k (q * degree g l) * koszulSign k (twist g y) *
      koszulSign k (twist g (l++(x::r))) := by
  have eq (r : ℤ) : koszulSign k r = Weight.χ k r := rfl
  simp only [eq,← Weight.sign_sum]
  apply Weight.sign_congr
  rw [passage g q l y r x e,show 2*q*(l.length:ℤ) = 2*(q*l.length) by ring]
  omega

#print axioms suspend_step
#print axioms from_list
#print axioms join
#print axioms passage
#print axioms parity
end Unsuspend
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
