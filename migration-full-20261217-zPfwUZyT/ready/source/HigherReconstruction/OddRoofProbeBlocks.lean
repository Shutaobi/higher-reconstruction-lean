import HigherReconstruction.OddRoofGridVertex
import HigherReconstruction.DiagonalNormalTupleDetect
/-! The two unshuffle blocks retain their original order. Both their
suspended degree and their actual lower filtration are sums over the
index subsets, even for empty blocks. -/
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
namespace Probe
open scoped Classical
variable {n : ℕ} {p d : Fin n → ℤ} {s : Finset (Fin n)}
    {x : Fin n → LP k I} {i : Fin n} {r b : ℤ} {u v : Word k I}

def typed (p : Fin n → ℤ) (x : Fin n → LP k I) (i : Fin n) : Letter k I :=
  (p i,x i)

def order (s : Finset (Fin n)) := (List.finRange n).filter (fun i => i ∈ s)

theorem order_mem : i ∈ order s ↔ i ∈ s := by simp [order]

theorem order_unique (s : Finset (Fin n)) : (order s).Nodup :=
  (List.nodup_finRange n).filter _

theorem order_sum (s : Finset (Fin n)) (a : Fin n → ℤ) :
    ∑ i ∈ s, a i = ((order s).map a).sum := by
  have e : (order s).toFinset = s := by ext i; simp [order_mem]
  simpa only [e] using List.sum_toFinset a (order_unique s)

omit [Fintype I] [DecidableEq I] in
theorem all_part (x : Fin n → Letter k I) : part x univ = List.ofFn x := by
  simp [part,List.ofFn_eq_map]

def output (p : Fin n → ℤ) (s : Finset (Fin n)) :=
  (∑ i ∈ s, (p i-1)) + 1

omit [Fintype I] [DecidableEq I] in
theorem part_grade (p : Fin n → ℤ) (x : Fin n → LP k I) (s : Finset (Fin n)) :
    out (part (typed p x) s) = output p s := by
  rw [out,part,List.map_map,output,order_sum]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem total_grade (p : Fin n → ℤ) (x : Fin n → LP k I) :
    out (List.ofFn (typed p x)) = output p univ := by
  rw [← all_part,part_grade]

theorem output_add (p : Fin n → ℤ) (s : Finset (Fin n)) :
    output p s + output p sᶜ = output p univ + 1 := by
  simp only [output]
  have := sum_add_sum_compl s (fun i => p i-1)
  omega

def Fits (W : ℕ) (p d : Fin n → ℤ) (x : Fin n → LP k I) : Prop :=
  ∀ i, 1 ≤ d i ∧ x i ∈ Weight.space k I W (p i) (d i)

omit [Fintype I] in
theorem Fits.list (h : Fits W p d x) (l : List (Fin n)) :
    Bound W (l.map d).sum (l.map (typed p x)) := by
  induction l with
  | nil => exact .empty
  | cons i l ih => exact (Bound.one (h i).2 (h i).1).concat ih

omit [Fintype I] in
theorem Fits.block (h : Fits W p d x) (s : Finset (Fin n)) :
    Bound W (∑ i ∈ s, d i) (part (typed p x) s) := by
  rw [order_sum]
  exact h.list _

omit [Fintype I] in
theorem Fits.full (h : Fits W p d x) :
    Bound W (∑ i, d i) (List.ofFn (typed p x)) := by
  rw [← all_part]
  exact h.block univ

omit [Fintype I] in
theorem letter_pos (h : Bound W r u) (a : Letter k I) (ha : a ∈ u) :
    a.2 ∈ Weight.Pos k I W a.1 := by
  induction h with
  | empty => simp at ha
  | snoc _ e h ih =>
    rcases List.mem_append.mp ha with p | p
    · exact ih p
    rw [List.mem_singleton] at p
    subst a
    exact Weight.space_mono e h

#print axioms order_sum
#print axioms all_part
#print axioms output_add
#print axioms Fits.full
#print axioms letter_pos
end Probe
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
