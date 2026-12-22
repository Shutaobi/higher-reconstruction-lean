import HigherReconstruction.JLTrace
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation.SingleTrace
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
universe u v w z
variable {K : Type v} [Field K] [CharZero K] {A : Type w} {B : Type z}
    [Field A] [Field B]
variable {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {P : Palette K I} {Q : Palette K J} (D : Family A P) (G : Family B Q)
variable {f : MvPowerSeries I K} {g : MvPowerSeries J K}
variable (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I K)^3)
  (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J K)^3)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6500

/-- The odd multiplier in the descent is evaluated on the actual unary
part of q, not a second comparison picked after scalar transfer. -/
abbrev chosenOdd (q : D.GraphRoute G f g true) :=
  ((D.source f hf).odd_input (G.source g hg) q).odd.toStrict

theorem chosenOdd_downstairs {e : Bool} (q : D.GraphRoute G f g e) (h : e = true) :
    linear D G hf hg q = downstairs (chosenOdd D G hf hg (h ▸ q)) := by
  subst e
  rfl

theorem chosenOdd_point {e : Bool} (q : D.GraphRoute G f g e) (h : e = true) :
    let l := chosenOdd D G hf hg (h ▸ q)
    evenScalar (linear D G hf hg q) = (lambda l)^2 ∧
      normalized (linear D G hf hg q) g =
        ((lambda l)⁻¹^2).val • DiscChart.changeVars (oddGL l) g := by
  dsimp only
  rw [chosenOdd_downstairs D G hf hg q h]
  exact ⟨squared_period _,signed_substitution _ _⟩

variable {W : ℕ}
theorem chosenOdd_component (q : D.GraphRoute G f g true) (a : D.A4) (b : G.A4)
    (cos : Graph.COS41.{v,max v u} K) (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (dr : DRComponentInput K I) :
    Signed P Q (D.actual f) (G.actual g) (W:ℤ) (chosenOdd D G hf hg q) ∧
      downstairs (chosenOdd D G hf hg q) = linear D G hf hg q :=
  ⟨bare_odd D G a b hf hg cos q dr large,rfl⟩

#print axioms chosenOdd_downstairs
#print axioms chosenOdd_point
#print axioms chosenOdd_component
end HigherReconstruction.ResidueDual.Node.Chart.Equation.SingleTrace
end
