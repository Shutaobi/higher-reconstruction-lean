import HigherReconstruction.PeifferComplexResidual
/-! # §3.2, TeX 1428–1465: post-point comparison with one analytic certificate

The chosen comparison field is meant to be ℂ. Its embedding property
and analytic theorem are separate inputs. We descend after recovering
the primitive point, not the paper's arbitrary perfect generator T.
The base needs the algebraically closed field inputs in §3.2, not
merely characteristic zero. The returned contact does not select the
ambient mark, period class, or a prescribed coordinate substitution. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K Characteristic.K.Axis Characteristic.K.Axis.Residual
open Characteristic.K.HExt.Polar PrimeGrowth
open FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
open DiagonalRect DiagonalExterior DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open Characteristic.K.Axis.Hyper
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
universe u v w z
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
variable {K : Type v} [Field K] [CharZero K]
    (A : Type w) (B : Type z) [Field A] [Field B]
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 6500


/-- Chart-existence assumptions only on actually reduced split equations,
separate from the one §3.1 contact theorem on the presented charts. -/
def AnalyticRealization (L : Type u) [Fintype L] [DecidableEq L]
    (C : Type w) [Field C] : Prop :=
  ∀ (f : MvPowerSeries L K) (b : L → MvPowerSeries L K),
    Splits f b → HExt.Deep b → Presents C f b

theorem analytic_residual (ext : Universal k K) (ch : ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{u,u} k) (step : Crossing.{u,u} k)
    (cmp : Uniqueness.{v,max v u} K)
    (real₀ : AnalyticRealization (K:=K) ((E.split M).normalized.residual) A)
    (real₁ : AnalyticRealization (K:=K) ((F.split M).normalized.residual) B)
    (cert : Analytic (K:=K) ((E.split M).normalized.residual) ((F.split M).normalized.residual) A B)
    (read : E.ReadPoint F M) : E.ResidualContact F M := by
  obtain ⟨f,g,b,c,p,back⟩ :=
    E.reduce_residual F M ext ch nul ex.existence step.transport read
  apply back
  refine finish_analytic (e := (E.split M).normalized.o.isSome) (real₀ f b p.left p.left_deep) (real₁ g c p.right p.right_deep) ?_ cert
  intro X Y hx hy s t a a' U V
  rw [← hx, ← hy] at p
  exact X.keller_smith_reduced Y p cmp s t a a' U.map V.map

theorem analytic_finish [IsDomain R] [IsDomain S] (ext : Universal k K)
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{u,u} k) (step : Crossing.{u,u} k)
    (cmp : Uniqueness.{v,max v u} K)
    (real₀ : AnalyticRealization (K:=K) ((E.split M).normalized.residual) A)
    (real₁ : AnalyticRealization (K:=K) ((F.split M).normalized.residual) B)
    (cert : Analytic (K:=K) ((E.split M).normalized.residual) ((F.split M).normalized.residual) A B)
    (read : E.ReadPoint F M)
    (roots : HHPrimitive.Block.RootCondition k) (d : Three R) (d' : Three S) :
    Fintype.card (E.pairIndex M) = Fintype.card (F.pairIndex M) ∧
    Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S) :=
  E.finish F M roots d d' read (E.analytic_residual F M A B ext ch nul ex step cmp real₀ real₁ cert read)

#print axioms analytic_residual
#print axioms analytic_finish
end HigherReconstruction.ResidueDual.Node.Chart.Equation

