import HigherReconstruction.DiagonalSection31CFActualFixedGridRawSlot31
import HigherReconstruction.DiagonalSection31CFActualFixedGridRawDefectTail31
import HigherReconstruction.OddRoofProbeBoth

/-! For the actual fixed odd target, the two blocks of a signed
partition contain each varying input slot on exactly one side.
Therefore its true differential defect is linear in that slot. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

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
variable {P : Palette k I} {W : ℕ}
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical

open Function
open Probe (Linear typed away part_grade fixed_sign output total_grade)
variable [CharZero k] {R : Table P} (hW : 1 < W)
variable {n : ℕ}

omit [CharZero k] in
theorem fixedOutgoingSlot31 (x : Fin n → LP k I) (p : Fin n → ℤ)
    (i : Fin n) (s : Finset (Fin n)) :
    Linear (fun a => fixedOutgoing31 hW R (part (typed p (update x i a)) s)
      (part (typed p (update x i a)) sᶜ)) := by
  simp only [fixedOutgoing31,part_grade,br,← bracketL_eval]
  let B := bracketL (Unfold.wt true P.g) (output p s) (output p sᶜ) (k:=k)
  apply Linear.scale
  by_cases e : i ∈ s
  · simp only [away x p (show i ∉ sᶜ from notMem_compl.mpr e)]
    exact (fixedExtendOneBlockSlot31 (R:=R) hW x p e).post
      (B.flip (extend hW R (part (typed p x) sᶜ)))
  simp only [away x p e]
  exact (fixedExtendOneBlockSlot31 (R:=R) hW x p (mem_compl.mpr e)).post
    (B (extend hW R (part (typed p x) s)))

theorem fixedDefectLinear31 (o : Weight.Labels I) (x : Fin n → LP k I)
    (p : Fin n → ℤ) (i : Fin n) :
    Linear (fun a => fixedDefect31 hW R o p (update x i a)) := by
  simp only [fixedDefect31,fixedRaw31,total_grade,fixed_sign]
  apply Linear.minus
  · apply Linear.plus
    · exact (fixedExtendAllSlot31 (R:=R) hW x p i).post (dAt P .fixed (output p univ))
    apply Linear.scale
    exact Probe.sum univ (fun s a => koszul (typed p x) s •
      fixedOutgoing31 hW R (part (typed p (update x i a)) s) (part (typed p (update x i a)) sᶜ))
        (fun s => (fixedOutgoingSlot31 (R:=R) hW x p i s).scale _)
  exact Probe.sum univ (fun s a => koszul (typed p x) s •
    fixedIncoming31 hW R o (part (typed p (update x i a)) s) (part (typed p (update x i a)) sᶜ))
      (fun s => (fixedIncomingSlot31 (R:=R) hW o x p i s).scale _)

#print axioms fixedOutgoingSlot31
#print axioms fixedDefectLinear31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
