import HigherReconstruction.JLLinear

/-!
# The one selected reduction and its exact endpoint test
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
universe u v w z
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
variable {K : Type v} [Field K] [CharZero K] {A : Type w} {B : Type z}
    [Field A] [Field B]
    {T : Palette K ((E.split M).normalized.residual)}
    {S' : Palette K ((F.split M).normalized.residual)}
    (D : Family A T) (G : Family B S')
    {o : Labels (E.split M).normalized.residual} {W : ℕ}
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500

/-- The original residual charts, their split columns, and one fixed
comparison before any endpoint test. No contact or descent statement is
assumed inside this data. -/
structure SingleTrace where
  f : MvPowerSeries (E.split M).normalized.residual K
  g : MvPowerSeries (F.split M).normalized.residual K
  b : (E.split M).normalized.residual → MvPowerSeries (E.split M).normalized.residual K
  c : (F.split M).normalized.residual → MvPowerSeries (F.split M).normalized.residual K
  p : Reduced f g (E.split M).normalized.o.isSome b c
  q : D.GraphRoute G f g (E.split M).normalized.o.isSome

namespace SingleTrace
variable {E F M D G} (x : E.SingleTrace F M D G)

abbrev hf := x.p.left_deep.cubic x.p.left
abbrev hg := x.p.right_deep.cubic x.p.right

/-- The linear term is forced by the selected route q. -/
abbrev L := linear D G x.hf x.hg x.q

/-- Only the two components for this actual triple (f,g,L). -/
abbrev Boundary (Q : PolyComparison.Comparison T o W) : Prop :=
  EndpointRead Q x.L (D.actual x.f) (G.actual x.g) x.f x.g

theorem retained_actual (s : D.A4) (t : G.A4) (cos : Graph.COS41.{v,max v u} K)
    (large : 3*((Fintype.card (E.split M).normalized.residual:ℤ)+1) < (W:ℤ))
    (dr : (E.split M).normalized.o.isSome = true →
      DRComponentInput K (E.split M).normalized.residual) :
    Linked T S' (D.actual x.f) (G.actual x.g) (W:ℤ) x.L ∧
      ((E.split M).normalized.o.isSome = true →
        ∃ l, Signed T S' (D.actual x.f) (G.actual x.g) (W:ℤ) l ∧ downstairs l = x.L) :=
  retained D G x.hf x.hg s t cos x.q dr large

#print axioms L
#print axioms Boundary
#print axioms retained_actual
end SingleTrace
end HigherReconstruction.ResidueDual.Node.Chart.Equation

