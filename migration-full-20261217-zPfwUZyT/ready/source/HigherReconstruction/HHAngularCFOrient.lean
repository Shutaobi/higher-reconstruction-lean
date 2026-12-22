import HigherReconstruction.HHAngularCFSerial
/-! The all-ground contribution has a single sign depending on
the directed graph and the ground degrees, not on a colouring by
odd generators. The sign is computed from the unsimplified
multi-aerial tensor operator; the 1/n! is kept separate. -/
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
namespace Cubic
variable {G : Graph b m} {c : Colour b m I} {j : Fin (b+1) → Key I}


def depth (G : Graph b m) (d : Fin m → ℤ) (e : Slot b m) : ℤ :=
  ∑ j : Fin m, if address (.inr j : Vertex b m) < address (G.dst e) then
    d j - ∑ t, if position e < position t ∧ G.dst t = .inr j then (1:ℤ) else 0
    else 0

def pureSign (G : Graph b m) (d : Fin m → ℤ) : ℤ :=
  (-1:ℤ) * m + (∑ e, (1 - depth G d e)) - exchanges b m + CF.suspend d

variable (G : Graph b m) (c : Colour b m I) (a : Eligible G)
    (x : ∀ e, ∃ i,c e = some i) (d : Fin m → ℤ)

include x in
theorem standard (e : Slot b m) : axisDegree (c e) = 1 := by
  obtain ⟨_,h⟩ := x e
  rw [h]
  rfl

include x a in
theorem prefix_degree (e : Slot b m) :
    before G c (Sum.elim (fun _ => 0) d) e (G.dst e) = depth G d e := by
  have no (t : Slot b m) (i : Fin (b+1)) : G.dst t ≠ Sum.inl i := by
    obtain ⟨u,h⟩ := a.target t
    simp [h]
  rw [before,Fintype.sum_sum_type]
  simp only [remains,dual,standard c x,sub_self,ite_self,sum_const_zero,add_zero,
    body,Sum.elim_inl,no,and_false,if_false,zero_add,Sum.elim_inr]
  rfl

include x a in
theorem signed_degree :
    exponent G c (Sum.elim (fun _ => 0) d) = pureSign G d := by
  rw [exponent,pureSign]
  simp only [operator,originalDegree,dual,standard c x,sub_self,ite_self,
    sum_const_zero,add_zero,Sum.elim_inl,one_mul,zero_mul,sub_zero,zero_sub,
    prefix_degree G c a x]
  rfl

def readGround (m : ℕ) (r : List ℤ) : Fin m → ℤ := fun i => r[i.val]?.getD 0 + 1

def divide (k : Type) [Field k] (G : Graph b m) (r : List ℤ) : k :=
  ((b+1).factorial:k)⁻¹ * Weight.χ k (pureSign G (readGround m r))

theorem multiply_back (r : List ℤ) :
    ((b+1).factorial:k) * divide k G r = Weight.χ k (pureSign G (readGround m r)) := by
  have a : ((b+1).factorial:k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [divide,← mul_assoc,mul_inv_cancel₀ a,one_mul]

variable {G c} (o : Weight.Labels I) (P : Palette k I) (w : Fin m → E P)

theorem no_move (h : Large j) : eulerMove o (profile j) = 0 := by
  apply sum_eq_zero
  intro i _
  simp [profile,(h i).1,Weight.eta]

theorem read_degrees :
    readGround m ((List.ofFn w).map (fun t => P.g t.1)) =
      fun i => P.g (w i).1 + 1 := by
  funext i
  rw [readGround,List.map_ofFn,List.getElem?_eq_getElem (by simp)]
  simp

theorem power_free (h : Large j) : parityDegree P (profile j) (signs P w) =
    Sum.elim (fun _ => 0) (readGround m ((List.ofFn w).map (fun t => P.g t.1))) := by
  rw [read_degrees]
  funext v
  cases v with
  | inr i => rfl
  | inl i => simp [parityDegree,profile,(h i).1,Weight.theta,Weight.eta]

theorem orient (a : Eligible G) (h : Large j) (v : binds G c (profile j)) :
    prefactor P o G c (profile j) (signs P w) =
      (multiplicity (profile j):k) *
        (((b+1).factorial:k) * divide k G ((List.ofFn w).map (fun t => P.g t.1))) := by
  rw [prefactor,power_free P w h,no_move o h,zero_add,
    signed_degree G c a (exterior h v),multiply_back]

#print axioms prefix_degree
#print axioms signed_degree
#print axioms multiply_back
#print axioms power_free
#print axioms orient
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
