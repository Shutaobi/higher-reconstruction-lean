import HigherReconstruction.OddRoofProbeLinear
import HigherReconstruction.OddRoofProbeUpdate
/-! One active coordinate for each term of the shifted coalgebra
identity, including the cases where it enters either leg of the
source bracket or occurs strictly after that bracket. -/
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
open Function
variable {T : Series P W} (o : Weight.Labels I)

theorem Whole.one_block (h : Whole T) (x : Fin n → LP k I) (p : Fin n → ℤ)
    (hi : i ∈ s) : Linear (fun a => T.U (part (typed p (update x i a)) s)) := by
  obtain ⟨l,r,e⟩ := here x p hi
  simp only [e]
  exact h l r _

theorem Whole.all (h : Whole T) (x : Fin n → LP k I) (p : Fin n → ℤ) (i : Fin n) :
    Linear (fun a => T.U (List.ofFn (typed p (update x i a)))) := by
  simpa only [all_part] using h.one_block x p (mem_univ i)

theorem Whole.binary (h : Whole T) (u v t : Word k I) (r : ℤ) :
    Linear (fun a => T.incoming o (u++(r,a)::v) t) := by
  match u,v with
  | [],[b] =>
    exact (h [] t (r+b.1)).pre (Weight.χ k (r-1) • (Weight.br o r b.1).flip b.2)
  | [b],[] =>
    exact (h [] t (b.1+r)).pre (Weight.χ k (shift b) • Weight.br o b.1 r b.2)
  | [],[] | [],_::_::_ | [_],_::_ | [_,_],_ | _::_::_::_,_ => exact zero (P:=P)

theorem Whole.trailer (h : Whole T) (u v t : Word k I) (r : ℤ) :
    Linear (fun a => T.incoming o t (u++(r,a)::v)) := by
  match t with
  | [b,c] => exact h (combine o b c::u) v r
  | [] | [_] | _::_::_::_ => exact zero

theorem Whole.incoming (h : Whole T) (x : Fin n → LP k I) (p : Fin n → ℤ)
    (i : Fin n) (s : Finset (Fin n)) :
    Linear (fun a => T.incoming o (part (typed p (update x i a)) s)
      (part (typed p (update x i a)) sᶜ)) := by
  by_cases e : i ∈ s
  · obtain ⟨l,r,hl⟩ := here x p e
    simp only [hl,away x p (show i ∉ sᶜ from notMem_compl.mpr e)]
    exact h.binary o l r _ _
  obtain ⟨l,r,hl⟩ := here x p (mem_compl.mpr e)
  simp only [hl,away x p e]
  exact h.trailer o l r _ _

#print axioms Whole.all
#print axioms Whole.binary
#print axioms Whole.trailer
#print axioms Whole.incoming
end Probe
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
