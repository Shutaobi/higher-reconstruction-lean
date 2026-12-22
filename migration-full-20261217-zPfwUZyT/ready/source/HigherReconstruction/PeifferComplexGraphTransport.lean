import HigherReconstruction.PeifferComplexGraph
/-! # §3.2 through literal canonical angular graphs, without Classify -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt.Unary.Monomial Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
universe u v w z
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
variable {K : Type v} [Field K] [CharZero K]
    {A : Type w} {B : Type z} [Field A] [Field B]
    {T : Palette K ((E.split M).normalized.residual)}
    {S' : Palette K ((F.split M).normalized.residual)}
    (D : Family A T) (G : Family B S')
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 275000
set_option maxRecDepth 6500

/-- The remaining analytic input is a single implication on chosen
canonical graph families after a literal unmarked all-arity morphism.
It does not contain or quantify over a chart realization or Smith target. -/
def GraphCertificate : Prop :=
  ∀ (f : MvPowerSeries (E.split M).normalized.residual K)
    (g : MvPowerSeries (F.split M).normalized.residual K) (d : Bool),
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (E.split M).normalized.residual K)^3 →
    g ∈ IsLocalRing.maximalIdeal (MvPowerSeries (F.split M).normalized.residual K)^3 →
    D.GraphRoute G f g d → Contact f g

theorem graph_residual (ext : Universal k K) (ch : ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{u,u} k) (step : Crossing.{u,u} k)
    (cmp : Uniqueness.{v,max v u} K)
    (s : D.A4) (t : G.A4) (cert : E.GraphCertificate F M D G)
    (read : E.ReadPoint F M) : E.ResidualContact F M := by
  obtain ⟨f,g,b,c,p,back⟩ :=
    E.reduce_residual F M ext ch nul ex.existence step.transport read
  obtain ⟨U⟩ := D.selected_route G s t p cmp
  exact back (cert f g _ (p.left_deep.cubic p.left) (p.right_deep.cubic p.right) U)

theorem graph_finish [IsDomain R] [IsDomain S] (ext : Universal k K)
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{u,u} k) (step : Crossing.{u,u} k)
    (cmp : Uniqueness.{v,max v u} K)
    (s : D.A4) (t : G.A4) (cert : E.GraphCertificate F M D G)
    (read : E.ReadPoint F M)
    (roots : HHPrimitive.Block.RootCondition k) (d : Three R) (d' : Three S) :
    Fintype.card (E.pairIndex M) = Fintype.card (F.pairIndex M) ∧
    Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S) :=
  E.finish F M roots d d' read (E.graph_residual F M D G ext ch nul ex step cmp s t cert read)

#print axioms graph_residual
#print axioms graph_finish
end HigherReconstruction.ResidueDual.Node.Chart.Equation

