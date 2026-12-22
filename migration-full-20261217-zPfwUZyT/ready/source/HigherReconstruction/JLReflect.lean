import HigherReconstruction.JLChoose

/-!
# One endpoint certificate at the chosen route suffices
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

namespace Selector
variable {E F M D G} (H : E.Selector F M D G)
  (ch : Moser.AffineZariski.ChevalleyOpen k)
  (nul : Moser.InverseLimit.AffineNullstellensatz k)
  (r : E.ReadPoint F M)
  (cos : Graph.COS41.{v,max v u} K)
  (Q : PolyComparison.Comparison T o W) (inj : Function.Injective Q.pi₀)
  (large : 3*((Fintype.card (E.split M).normalized.residual:ℤ)+1) < (W:ℤ))
  (dr : (E.split M).normalized.o.isSome = true →
    DRComponentInput K (E.split M).normalized.residual)

include cos inj large dr in
theorem from_one (e : (H.once ch nul r).Boundary Q) : E.ResidualContact F M := by
  let x := H.once ch nul r
  have h := x.retained_actual H.a H.b cos large dr
  exact H.descent ch nul r (h.1.read_contact Q inj e large x.hf x.hg)

include cos large dr in
theorem from_uniform (e : E.EndpointReads F M D G Q) : (H.once ch nul r).Boundary Q := by
  let x := H.once ch nul r
  have h := x.retained_actual H.a H.b cos large dr
  exact e x.f x.g x.hf x.hg x.L h.1

#print axioms from_one
#print axioms from_uniform
end Selector
end HigherReconstruction.ResidueDual.Node.Chart.Equation

