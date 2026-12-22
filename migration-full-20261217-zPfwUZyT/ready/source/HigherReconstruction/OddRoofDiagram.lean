import HigherReconstruction.OddRoofNetwork
import HigherReconstruction.OddRoofMC

/-! Marked-endpoint alternative. The equation is assumed only on the
parity graph sum before unfolding. It is not inferred from graph shapes.
An independent proof of that analytic input belongs upstream. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}
variable [CharZero k] (N : Graph.Network P)

def ParitySquare : Prop := (insertionBar P.g N.m).comp (insertionBar P.g N.m) = 0

theorem odd_MC_iff {M : ℤ} (large : 3*((Fintype.card I:ℤ)+1) < M) :
    MC P .fixed M (oddPoint P N) ↔
      (insertionBar (gr P) (operations P N true)).comp
        (insertionBar (gr P) (operations P N true)) = 0 := by
  rw [MC,and_iff_right (odd_positive P N large)]
  have h := corrected_square (d P) (uncurved_graph P N true) (graph_graded P N true)
  rw [d,dg₁_m] at h
  exact h

theorem even_MC_iff {M : ℤ} (large : 3*((Fintype.card I:ℤ)+1) < M) :
    MC P .even M (evenPoint P N) ↔
      (insertionBar (wt false P.g) (operations P N false)).comp
        (insertionBar (wt false P.g) (operations P N false)) = 0 := by
  rw [MC,and_iff_right (even_positive P N large)]
  have h := corrected_square (dg₀ P) (uncurved_graph P N false) (graph_graded P N false)
  rw [dg₀_m] at h
  exact h

theorem diagram {M : ℤ} (large : 3*((Fintype.card I:ℤ)+1) < M) (sq : ParitySquare P N) :
    MC P .fixed M (oddPoint P N) ∧ MC P .odd M (oddPoint P N) ∧
    restrict P (oddPoint P N) = evenPoint P N ∧ MC P .even M (evenPoint P N) := by
  have a := (odd_MC_iff P N large).mpr (N.grade.square true sq)
  have b := map_MC P (literal_DR P M) a
  rw [endpoint_restrict] at b
  exact ⟨a,map_MC P (inclusion_DR P M) a,endpoint_restrict P N,b⟩

#print axioms odd_MC_iff
#print axioms even_MC_iff
#print axioms diagram
end Prism
end Taylor
end HigherReconstruction.OddRoof
