import HigherReconstruction.HHAngularCFInterchange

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

section
variable {S : Type} (q : S → S → ℤ)

def orderSum : List S → ℤ
  | [] => 0
  | a::t => (t.map (fun u => q u a)).sum + orderSum t

theorem order_map {T : Type} (f : T → S) (t : List T) :
    orderSum q (t.map f) = orderSum (fun u v => q (f u) (f v)) t := by
  induction t with
  | nil => rfl
  | cons a t ih => rw [List.map_cons,orderSum,orderSum,ih,List.map_map]; rfl

theorem order_swap (l : List S) (a b : S) (r : List S) :
    orderSum q (l++a::b::r) + q a b = orderSum q (l++b::a::r) + q b a := by
  induction l with
  | nil => simp only [List.nil_append,orderSum,List.map_cons,List.sum_cons]; omega
  | cons i l ih =>
    simp only [List.cons_append,orderSum,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega

end

theorem order_index (q : Slot b m → Slot b m → ℤ) (t : List (Slot b m))
    (s : t.Pairwise afterSlot) (h : t.Nodup) :
    orderSum q t =
      ∑ u ∈ t.toFinset, ∑ v ∈ t.toFinset, if position u < position v then q u v else 0 := by
  induction t with
  | nil => simp [orderSum]
  | cons a t ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp h
    obtain ⟨s1,s2⟩ := List.pairwise_cons.mp s
    have p (u) (hu : u ∈ t.toFinset) : position u < position a := by
      have u' := List.mem_toFinset.mp hu
      exact lt_of_le_of_ne (s1 u u') (fun e => h1 ((position_injective e) ▸ u'))
    have z : a ∉ t.toFinset := by simpa only [List.mem_toFinset] using h1
    rw [orderSum,← List.sum_toFinset _ h2,ih s2 h2,List.toFinset_cons,sum_insert z]
    have h0 : (∑ v ∈ insert a t.toFinset,if position a < position v then q a v else 0) = 0 := by
      rw [sum_insert z,if_neg (lt_irrefl _),zero_add]
      exact sum_eq_zero fun v hv => if_neg (not_lt.mpr (p v hv).le)
    rw [h0,zero_add,← sum_add_distrib]
    apply sum_congr rfl
    intro u hu
    rw [sum_insert z,if_pos (p u hu)]

def common : ℤ :=
  ((∑ i, originalDegree G c d i) - 1) * (m:ℤ)
    + (∑ t,initial G c d t) - exchanges b m + CF.suspend (groundDegree d)

theorem exponent_order :
    exponent G c d = common G c d + orderSum (pair G c) (reverseSlots b m) := by
  have u : (reverseSlots b m).toFinset = univ := by ext t;simp [slots_total]
  simp only [exponent,operator_exact,sum_add_distrib,common,order_index _ _ slots_sorted slots_unique,u]
  omega

#print axioms order_map
#print axioms order_swap
#print axioms order_index
#print axioms exponent_order
end OrderingSign
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
