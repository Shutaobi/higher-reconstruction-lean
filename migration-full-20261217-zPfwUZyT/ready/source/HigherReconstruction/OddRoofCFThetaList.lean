import HigherReconstruction.OddRoofCFSlot
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace CFSource

open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open Weight (Labels eta theta aboveCount belowCount χ wedgeL blade contractL dL Grade Colour)

variable {i j t : Key I} {X Y : LP k I} 

namespace Relabel
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ExteriorFiniteBasis
open HigherReconstruction.FormalSeriesPartial
open Weight.CellLink (joint joint_eq joint_total joint_total_support)
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle (aerialInput)
set_option synthInstance.maxHeartbeats 180000

variable {a : Option I → ℕ} {d : ℤ} {v : Exterior k I}

open Weight.CellLink (rel vector)
def below (o : Labels I) (i : I) (l : List I) : ℕ :=
  belowCount o (some i) (l.toFinset.map Function.Embedding.some)

omit [Fintype I] in
theorem below_head (o : Labels I) (i : I) {l : List I}
    (hs : ∀ j ∈ l, Weight.CellLink.rel o i j) : below o i (i::l) = 0 := by
  unfold below belowCount
  rw [Finset.filter_eq_empty_iff.mpr,Finset.card_empty]
  intro b h
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
  rw [List.mem_toFinset,List.mem_cons] at hj
  rcases hj with rfl|hj
  · exact lt_irrefl _
  exact not_lt.mpr (hs j hj)

omit [Fintype I] in
theorem below_next (o : Labels I) {i j : I} {l : List I}
    (hs : ∀ t ∈ l, Weight.CellLink.rel o j t) (hn : j ∉ l) (hi : i∈l) :
    below o i (j::l) = 1 + below o i l := by
  have hj : some j ∉ l.toFinset.map Function.Embedding.some := by simpa using hn
  have ht : o (some j) < o (some i) :=
    lt_of_le_of_ne (hs i hi) (fun e => hn ((Option.some.inj (o.injective e)).symm ▸ hi))
  rw [below,below,List.toFinset_cons,Finset.map_insert]
  change belowCount o (some i) (insert (some j) _) = _
  rw [Weight.below_insert o (some i) hj, if_pos ht]

theorem signed_erase (o : Labels I) (k : Type) [Field k] [CharZero k] (i : I) {l : List I}
    (hn : l.Nodup) (hs : l.Sorted (Weight.CellLink.rel o)) :
    Edge.D k i (wedge k l) =
      if i ∈ l then χ k (below o i l : ℤ) • wedge k (l.erase i) else 0 := by
  induction l with
  | nil => exact Edge.D_one i |>.trans (if_neg (by simp)).symm
  | cons j l ih =>
    rw [List.nodup_cons] at hn
    rw [List.sorted_cons] at hs
    rw [wedge_cons,Edge.D_cons,ih hn.2 hs.2]
    by_cases h : i=j
    · subst j
      rw [if_pos rfl,if_neg hn.1,if_pos List.mem_cons_self,mul_zero,sub_zero,
        below_head o i hs.1,Nat.cast_zero,show χ k 0 = 1 from if_pos rfl,
        one_smul,List.erase_cons_head]
    rw [if_neg h]
    by_cases hi : i ∈ l
    · rw [if_pos hi,if_pos (List.mem_cons_of_mem j hi),zero_sub,
        below_next o hs.1 hn.1 hi,Nat.cast_add,Nat.cast_one, add_comm (1:ℤ),
        Weight.sign_step,neg_smul,List.erase_cons_tail (by simpa using Ne.symm h),
        wedge_cons,mul_smul_comm]
    simp [hi,h]

omit [Fintype I] in
theorem sort_erase (o : Labels I) (i : I) (S : Finset I) :
    (S.sort (Weight.CellLink.rel o)).erase i = (S.erase i).sort (Weight.CellLink.rel o) := by
  have hn := S.sort_nodup (Weight.CellLink.rel o)
  have hs := S.sort_sorted (Weight.CellLink.rel o)
  have he : ((S.sort (Weight.CellLink.rel o)).erase i).toFinset = S.erase i := by
    ext j
    rw [List.mem_toFinset,hn.mem_erase_iff,Finset.mem_sort,Finset.mem_erase]
  rw [← he]
  exact ((List.toFinset_sort (Weight.CellLink.rel o) (hn.erase i)).mpr
    (List.Pairwise.sublist List.erase_sublist hs)).symm

theorem theta_vector (o : Labels I) (k : Type) [Field k] [CharZero k] (i : I) (S : Finset I) :
    Edge.D k i (vector o k S) =
      if i∈S then χ k (belowCount o (some i) (S.map Function.Embedding.some) : ℤ) •
        vector o k (S.erase i) else 0 := by
  rw [Weight.CellLink.vector,signed_erase o k i (S.sort_nodup _) (S.sort_sorted _),sort_erase,
    below,Finset.sort_toFinset]
  simp only [Finset.mem_sort,Weight.CellLink.vector]

#print axioms below_head
#print axioms below_next
#print axioms signed_erase
#print axioms sort_erase
#print axioms theta_vector
end Relabel
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
