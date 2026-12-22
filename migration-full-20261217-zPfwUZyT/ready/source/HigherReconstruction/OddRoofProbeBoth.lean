import HigherReconstruction.OddRoofProbeLocal
import HigherReconstruction.OddRoofProbeDefect
/-! Linearity of the actual Taylor defect in every input, including
all signs and both target bracket positions. -/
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

theorem Whole.outgoing (h : Whole T) (x : Fin n → LP k I) (p : Fin n → ℤ)
    (i : Fin n) (s : Finset (Fin n)) :
    Linear (fun a => T.outgoing (part (typed p (update x i a)) s)
      (part (typed p (update x i a)) sᶜ)) := by
  simp only [Series.outgoing,part_grade,br,← bracketL_eval]
  let B := bracketL (Unfold.wt false P.g) (output p s) (output p sᶜ) (k:=k)
  apply Linear.scale
  by_cases e : i ∈ s
  · simp only [away x p (show i ∉ sᶜ from notMem_compl.mpr e)]
    exact (h.one_block x p e).post (B.flip (T.U (part (typed p x) sᶜ)))
  simp only [away x p e]
  exact (h.one_block x p (mem_compl.mpr e)).post (B (T.U (part (typed p x) s)))

variable [CharZero k]

theorem Whole.defect_linear (h : Whole T) (x : Fin n → LP k I) (p : Fin n → ℤ)
    (i : Fin n) : Linear (fun a => defect T o p (update x i a)) := by
  simp only [defect,raw,total_grade,fixed_sign]
  apply Linear.minus
  · apply Linear.plus
    · exact (h.all x p i).post (dAt P .even (output p univ))
    apply Linear.scale
    exact Probe.sum univ (fun s a => koszul (typed p x) s •
      T.outgoing (part (typed p (update x i a)) s) (part (typed p (update x i a)) sᶜ))
        (fun s => (h.outgoing x p i s).scale _)
  exact Probe.sum univ (fun s a => koszul (typed p x) s •
    T.incoming o (part (typed p (update x i a)) s) (part (typed p (update x i a)) sᶜ))
      (fun s => (h.incoming o x p i s).scale _)

#print axioms Whole.outgoing
#print axioms Whole.defect_linear
end Probe
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
