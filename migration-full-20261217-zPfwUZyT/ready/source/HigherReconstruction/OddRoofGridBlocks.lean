import HigherReconstruction.OddRoofGridSlice
/-! Evaluating each unshuffle term on homogeneous monomials reads
only the original finite-key table and the source structure constants.
These formulas do not call the completed Taylor series. -/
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

variable {n : ℕ}

def sublist (j : Fin n → Key I) (s : Finset (Fin n)) :=
  (Probe.order s).map j

def inside (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (js ks : List (Key I)) :
    Arrays P :=
  match js with
  | [i,j] => reducePair hw R o i j ks
  | _ => 0

def outside (R : Table P) (js ks : List (Key I)) : Arrays P :=
  Weight.χ k (index js - 1) • br P .even (index js) (index ks) (R js) (R ks)

variable [CharZero k] (hw : 1 < W) {R : Table P} (g : Certified W R)

omit [Fintype I] [CharZero k] in
theorem sub_good {j : Fin n → Key I} (h : ∀ i, 1 ≤ Weight.wt W (j i))
    (s : Finset (Fin n)) : Good W (sublist j s) := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact h i

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem sub_part (k : Type) [Field k] (j : Fin n → Key I) (s : Finset (Fin n)) :
    part (fun i => atom k (j i)) s = letters k (sublist j s) := by
  rw [letters,sublist,List.map_map]
  rfl

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem all_letters (k : Type) [Field k] (j : Fin n → Key I) :
    List.ofFn (fun i => atom k (j i)) = letters k (List.ofFn j) := by
  rw [letters,List.map_ofFn]
  rfl

theorem inside_read (o : Weight.Labels I) (hj : Good W js) (hk : Good W ks) :
    (series hw g).incoming o (letters k js) (letters k ks) =
      inside hw R o js ks := by
  match js with
  | [] | [_] | _::_::_::_ => rfl
  | [i,j] => exact exact_pair hw g o (i:=i) (j:=j) (hj i (by simp)) (hj j (by simp)) hk

theorem outside_read (hj : Good W js) (hk : Good W ks) :
    (series hw g).outgoing (letters k js) (letters k ks) = outside R js ks := by
  rw [Series.outgoing,out_letters,out_letters,recover hw g hj,recover hw g hk,outside]

#print axioms sub_part
#print axioms all_letters
#print axioms inside_read
#print axioms outside_read
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
