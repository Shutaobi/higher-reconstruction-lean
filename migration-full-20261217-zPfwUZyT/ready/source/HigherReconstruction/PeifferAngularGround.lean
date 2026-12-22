import HigherReconstruction.PeifferAngularContact
import HigherReconstruction.PeifferComplexGraphTransport
/-! # End-to-end §3.2 with only the precise filtered-analytic reads outstanding -/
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
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 290000
set_option maxRecDepth 6500

/-- These are only the two vertex/component reads in a fixed even formal
comparison Q, not a contact assertion, an abstract path, or injectivity. -/
def EndpointReads (Q : PolyComparison.Comparison T o W) : Prop :=
  ∀ (f : MvPowerSeries (E.split M).normalized.residual K)
    (g : MvPowerSeries (F.split M).normalized.residual K),
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (E.split M).normalized.residual K)^3 →
    g ∈ IsLocalRing.maximalIdeal (MvPowerSeries (F.split M).normalized.residual K)^3 →
    ∀ (L : Unary.Strict
      (evenWeights K (E.split M).normalized.residual)
      (evenWeights K (F.split M).normalized.residual)),
    Linked T S' (D.actual f) (G.actual g) (W:ℤ) L →
    EndpointRead Q L (D.actual f) (G.actual g) f g

theorem graph_certificate_of_read (s : D.A4) (t : G.A4)
    (cos : Graph.COS41.{v,max v u} K)
    (Q : PolyComparison.Comparison T o W) (inj : Function.Injective Q.pi₀)
    (large : 3*((Fintype.card (E.split M).normalized.residual:ℤ)+1) < (W:ℤ))
    (dr : DRComponentInput K (E.split M).normalized.residual)
    (read : E.EndpointReads F M D G Q) :
    E.GraphCertificate F M D G := by
  intro f g e hf hg q
  exact graph_read_contact D G Q inj s t cos q large hf hg (fun _ => dr) (read f g hf hg)

theorem graph_residual_of_read (ext : Universal k K)
    (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{u,u} k) (step : Crossing.{u,u} k)
    (cmp : Uniqueness.{v,max v u} K)
    (s : D.A4) (t : G.A4) (cos : Graph.COS41.{v,max v u} K)
    (Q : PolyComparison.Comparison T o W) (inj : Function.Injective Q.pi₀)
    (large : 3*((Fintype.card (E.split M).normalized.residual:ℤ)+1) < (W:ℤ))
    (dr : (E.split M).normalized.o.isSome = true →
      DRComponentInput K (E.split M).normalized.residual)
    (read : E.EndpointReads F M D G Q) (r : E.ReadPoint F M) :
    E.ResidualContact F M := by
  obtain ⟨f,g,b,c,p,back⟩ :=
    E.reduce_residual F M ext ch nul ex.existence step.transport r
  obtain ⟨q⟩ := D.selected_route G s t p cmp
  have hf := p.left_deep.cubic p.left
  have hg := p.right_deep.cubic p.right
  exact back (graph_read_contact D G Q inj s t cos q large hf hg dr (read f g hf hg))

#print axioms graph_certificate_of_read
#print axioms graph_residual_of_read
end HigherReconstruction.ResidueDual.Node.Chart.Equation

