import HigherReconstruction.OddRoofFlowInterval
import HigherReconstruction.OddRoofProbeBlocks
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
/-! Unshuffle multiplicities on a repeated degree-one tuple.
Every suspended input has degree zero: the Koszul signs disappear
but the binomial multiplicities do not. -/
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
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

namespace Vertex
variable {n i j : ℕ} {x : LP k I} {T : Series P W}

omit [CharZero k] in
theorem count {A : Type} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    (∑ s : Finset (Fin n), f s.card) =
      ∑ i ∈ range (n+1), (n.choose i) • f i := by
  have e : (univ : Finset (Fin n)).powerset = univ := by ext s; simp
  rw [← e,sum_powerset]
  simp only [sum_powersetCard,card_univ,Fintype.card_fin]

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem selected (s : Finset (Fin n)) (x : LP k I) :
    part (fun _ => (1,x)) s = List.replicate s.card (1,x) := by
  have e : (Probe.order s).toFinset = s := by ext t; simp [Probe.order_mem]
  have h : (Probe.order s).length = s.card :=
    (List.toFinset_card_of_nodup (Probe.order_unique s)).symm.trans (congrArg _ e)
  change (Probe.order s).map (fun _ => (1,x)) = _
  rw [List.map_const',h]

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem equal_sign (s : Finset (Fin n)) (x : LP k I) :
    koszul (fun _ => (1,x)) s = 1 := by simp [koszul,shift,Weight.χ]

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem ones (x : LP k I) (n : ℕ) :
    out (List.replicate n (1,x)) = 1 := out_repeat _ _ []

def plain (T : Series P W) (x : LP k I) (n : ℕ) :=
  T.U (List.replicate n (1,x))

def withPair (T : Series P W) (o : Weight.Labels I) (x : LP k I) (n : ℕ) :=
  T.U ((2,Weight.br o 1 1 x x)::List.replicate n (1,x))

omit [CharZero k] in
theorem pair_term (T : Series P W) (o : Weight.Labels I) (x : LP k I) (i n : ℕ) :
    T.incoming o (List.replicate i (1,x)) (List.replicate (n-i) (1,x)) =
      if i = 2 then withPair T o x (n-2) else 0 := by
  match i with
  | 0 | 1 | _+3 => rfl
  | 2 =>
    have e : combine o (1,x) (1,x) = (2,Weight.br o 1 1 x x) := by
      simp [combine,shift,Weight.χ]
    change T.U (combine o (1,x) (1,x)::List.replicate (n-2) (1,x)) = _
    rw [e,if_pos rfl]
    rfl

omit [CharZero k] in
theorem bracket_term (T : Series P W) (x : LP k I) (i j : ℕ) :
    T.outgoing (List.replicate i (1,x)) (List.replicate j (1,x)) =
      br P .even 1 1 (plain T x i) (plain T x j) := by
  rw [Series.outgoing,ones,ones,sub_self]
  simp only [Weight.χ,Int.zero_emod,if_true,one_smul,plain]

#print axioms count
#print axioms selected
#print axioms equal_sign
#print axioms pair_term
#print axioms bracket_term
end Vertex
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
