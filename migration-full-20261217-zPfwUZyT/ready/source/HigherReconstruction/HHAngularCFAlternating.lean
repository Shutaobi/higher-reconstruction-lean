import HigherReconstruction.HHAngularCFOrderSum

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

namespace OrderingSign
variable (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (e f : Slot b m) (v : Vertex b m)

open Equiv
variable {S : Type} [DecidableEq S] {V : Type} [AddCommGroup V]
    (F : List S → V)

def Alternates : Prop :=
  ∀ (l r : List S) (x y : S), x ≠ y → F (l++x::y::r) = -F (l++y::x::r)

theorem through (h : Alternates F) (z r : List S) (x y : S) (hx : x ∉ z) (hy : y ∉ z)
    (ne : x ≠ y) (l : List S) :
    F (l++x::(z++y::r)) = -F (l++y::(z++x::r)) := by
  induction z generalizing l with
  | nil => exact h l r _ _ ne
  | cons i z ih =>
    simp only [List.mem_cons,not_or] at hx hy
    have j := ih hx.2 hy.2 (l++[i])
    simp only [List.append_assoc,List.cons_append,List.nil_append] at j
    rw [List.cons_append,List.cons_append,h l _ x i hx.1,h l _ y i hy.1,j]

theorem disjoint_map (l : List S) (x y : S) (hx : x ∉ l) (hy : y ∉ l) :
    l.map (swap x y) = l := by
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  exact fun z hz => swap_apply_of_ne_of_ne (fun e => hx (e ▸ hz)) (fun e => hy (e ▸ hz))

theorem first_order (h : Alternates F) (l z r : List S) (x y : S) (ne : x ≠ y)
    (H : (l++x::(z++y::r)).Nodup) :
    F ((l++x::(z++y::r)).map (swap x y)) = -F (l++x::(z++y::r)) := by
  obtain ⟨_,u,t⟩ := List.nodup_append.mp H
  obtain ⟨d,u'⟩ := List.nodup_cons.mp u
  obtain ⟨_,u'',t'⟩ := List.nodup_append.mp u'
  have a : x ∉ l := fun j => t _ j _ (by simp) rfl
  have b : y ∉ l := fun j => t _ j _ (by simp) rfl
  have c : x ∉ z := fun j => d (by simp [j])
  have e : y ∉ z := fun j => t' _ j _ (by simp) rfl
  have i : x ∉ r := fun j => d (by simp [j])
  have j := (List.nodup_cons.mp u'').1
  rw [List.map_append,List.map_cons,List.map_append,List.map_cons,swap_apply_left,swap_apply_right,
    disjoint_map _ _ _ a b,disjoint_map _ _ _ c e,disjoint_map _ _ _ i j]
  exact through F h z r y x e c ne.symm l

theorem transposition (h : Alternates F) (t : List S) (x y : S) (ne : x ≠ y)
    (hx : x ∈ t) (hy : y ∈ t) (H : t.Nodup) :
    F (t.map (swap x y)) = -F t := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  have a : y ∈ l ∨ y ∈ r := by simpa [ne.symm] using hy
  cases a with
  | inl q =>
    obtain ⟨l,z,rfl⟩ := List.append_of_mem q
    rw [List.append_assoc,List.cons_append] at H ⊢
    rw [swap_comm]
    exact first_order F h l z r _ _ ne.symm H
  | inr q =>
    obtain ⟨z,r,rfl⟩ := List.append_of_mem q
    exact first_order F h l z r _ _ ne H

theorem alternating_sign [Fintype S] [Module k V] (h : Alternates F) (t : List S)
    (all : ∀ x,x ∈ t) (H : t.Nodup) (π : Equiv.Perm S) :
    F (t.map π) = ((Equiv.Perm.sign π : ℤ) : k) • F t := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul π x y ne ih =>
    have q : ∀ x, x ∈ t.map π :=
      fun x => List.mem_map.mpr ⟨π.symm x,all _,π.apply_symm_apply _⟩
    have j := transposition F h _ x y ne (q _) (q _) (H.map π.injective)
    rw [List.map_map,ih] at j
    rw [map_mul,Equiv.Perm.sign_swap ne,neg_mul,one_mul,Units.val_neg,Int.cast_neg,neg_smul]
    exact j

#print axioms through
#print axioms disjoint_map
#print axioms first_order
#print axioms transposition
#print axioms alternating_sign
end OrderingSign
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
