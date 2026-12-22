import HigherReconstruction.JLTrace

/-!
# Select before testing any polynomial endpoint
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

/-- Named descent and comparison inputs only; these do not ask for
analytic endpoint reads, injectivity, or a contact statement. -/
structure Selector where
  ext : Universal k K
  ex : Kadeishvili.{u,u} k
  step : Crossing.{u,u} k
  cmp : Uniqueness.{v,max v u} K
  a : D.A4
  b : G.A4

namespace Selector
variable {E F M D G} (H : E.Selector F M D G)
  (ch : Moser.AffineZariski.ChevalleyOpen k)
  (nul : Moser.InverseLimit.AffineNullstellensatz k)
  (r : E.ReadPoint F M)

include H ch nul r in
theorem exists_trace :
    ∃ x : E.SingleTrace F M D G, Contact x.f x.g → E.ResidualContact F M := by
  obtain ⟨f,g,b,c,p,back⟩ :=
    E.reduce_residual F M H.ext ch nul (Kadeishvili.existence H.ex) (Crossing.transport H.step) r
  obtain ⟨q⟩ := D.selected_route G H.a H.b p H.cmp
  exact ⟨⟨f,g,b,c,p,q⟩,back⟩

/-- A single chosen comparison independent of any Q or endpoint-test data. -/
def once : E.SingleTrace F M D G :=
  Classical.choose (H.exists_trace ch nul r)

theorem descent :
    Contact (H.once ch nul r).f (H.once ch nul r).g → E.ResidualContact F M :=
  Classical.choose_spec (H.exists_trace ch nul r)

theorem independent (r' : E.ReadPoint F M) : H.once ch nul r = H.once ch nul r' := rfl

#print axioms exists_trace
#print axioms once
#print axioms descent
#print axioms independent
end Selector
end HigherReconstruction.ResidueDual.Node.Chart.Equation

