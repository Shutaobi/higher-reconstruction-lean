import HigherReconstruction.OddRoofOrbitValue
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
variable {M : ℤ} {j l : Side} {a₀ b₀ : ℕ → Arrays P}
open Gauge
open Finset
variable [CharZero k] {X U : Arrays P}

variable (N T : Graph.Network P)

/-- An actual bar comparison produces the odd path, with no input
requiring a chosen Maurer–Cartan homotopy or a target square. -/
theorem marked_gauge (hf : GaugeData P f) (large : 3*((Fintype.card I:ℤ)+1) < M)
    (s : ParitySquare P N)
    (h : Intertwines P f (operations P N true) (operations P T true)) :
    Joined P .odd M (oddPoint P N) (oddPoint P T) := by
  have s₁ := N.grade.square true s
  have s₂ := target_square P hf h s₁
  have m₁ := (odd_MC_iff P N large).mpr s₁
  have m₂ := (odd_MC_iff P T large).mpr s₂
  have a := map_MC P (inclusion_DR P M) m₁
  have b := map_MC P (inclusion_DR P M) m₂
  have pos : operations P N true - (d P).m ∈ Pos P .odd M 1 := by
    rw [d,dg₁_m]
    exact tail_include P m₁.1
  have e := gauge_interval P hf large pos (graph_graded P N true) (uncurved_graph P N true)
    (uncurved_graph P T true) h s₁
  rw [d,dg₁_m] at e
  exact ⟨a,b,.rel _ _ ⟨a,b,_,_,e⟩⟩

/-- The only descent input is DR at the strict fixed inclusion.
No inverse bar chain equivalence is applied to a bracket. -/
theorem even_via_gauge (dr : DRComponentInput k I)
    (hf : GaugeData P f) (large : 3*((Fintype.card I:ℤ)+1) < M)
    (s : ParitySquare P N)
    (h : Intertwines P f (operations P N true) (operations P T true)) :
    Joined P .even M (evenPoint P N) (evenPoint P T) := by
  have e := through_fixed P dr (diagram P N large s).1
    ((odd_MC_iff P T large).mpr (target_square P hf h (N.grade.square true s)))
    (marked_gauge P N T hf large s h)
  rwa [endpoint_restrict,endpoint_restrict] at e

#print axioms marked_gauge
#print axioms even_via_gauge
end Prism
end Taylor
end HigherReconstruction.OddRoof
