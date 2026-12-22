import HigherReconstruction.OddRoofFlowSeries
/-! Summation by arity. Each summand indexed by n has at least
weight n+1. In particular the first m summands are the exact residue
at cut m+1. -/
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


variable {p : ℤ} {f : ℕ → Arrays P}

def Growing (P : Palette k I) (W : ℕ) (p : ℤ) (f : ℕ → Arrays P) : Prop :=
  ∀ n : ℕ, f n ∈ tail P .even (W:ℤ) ((n:ℤ)+1) p

theorem Growing.adic (h : Growing P W p f) : Adic P .even (W:ℤ) p f :=
  ⟨fun n => tail_mono P (show 1 ≤ (n:ℤ)+1 by omega) (h n),
   fun m => ⟨m,fun n hn => tail_mono P (show (m:ℤ)+1 ≤ n+1 by omega) (h n)⟩⟩

variable [CharZero k]

open scoped Classical in
def total (P : Palette k I) (W : ℕ) (p : ℤ) (f : ℕ → Arrays P) : Arrays P :=
  if h : Growing P W p f then atOne P (j:=.even) (M:=W) (p:=p) ⟨f,h.adic⟩ else 0

theorem Growing.spec (h : Growing P W p f) :
    total P W p f ∈ Pos P .even (W:ℤ) p ∧ Reaches P .even (W:ℤ) p f (total P W p f) := by
  rw [total,dif_pos h]
  exact atOne_spec P _

theorem Growing.cut (h : Growing P W p f) (m : ℕ) :
    total P W p f - ∑ i ∈ range m, f i ∈ tail P .even (W:ℤ) ((m:ℤ)+1) p := by
  obtain ⟨N,hN⟩ := h.spec.2 m
  have e := hN _ (le_max_left N m)
  have h' := partial_diff P (a:=f) (j:=.even) (M:=W) (p:=p) (s:=(m:ℤ)+1)
    (fun i hi => tail_mono P (show (m:ℤ)+1 ≤ i+1 by omega) (h i)) (le_max_right N m)
  simpa only [sub_add_sub_cancel] using (tail P .even (W:ℤ) ((m:ℤ)+1) p).add_mem e h'

theorem Growing.unique (h : Growing P W p f) {x : Arrays P}
    (hx : ∀ m : ℕ, x - ∑ i ∈ range m, f i ∈ tail P .even (W:ℤ) ((m:ℤ)+1) p) :
    x = total P W p f := by
  apply sub_eq_zero.mp
  apply separated P (j:=.even) (M:=W) (p:=p)
  intro m
  simpa only [sub_sub_sub_cancel_right] using
    (tail P .even (W:ℤ) ((m:ℤ)+1) p).sub_mem (hx m) (h.cut m)

#print axioms Growing.adic
#print axioms Growing.spec
#print axioms Growing.cut
#print axioms Growing.unique
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
