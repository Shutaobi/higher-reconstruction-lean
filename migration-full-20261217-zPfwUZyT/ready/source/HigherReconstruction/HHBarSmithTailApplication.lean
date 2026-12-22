import HigherReconstruction.HHBarSmithTailTransfer
import HigherReconstruction.HHBarSmithTailResidue
import HigherReconstruction.HHBarSmithLeadProjected
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! Smith arXiv:1910.01096v3, §3.1 (15)–(16), Lemma 3.3 and §3.2
Proposition 3.5/Lemma 3.6, stated separately on explicit operators.
No assumed equivalence Φ or invertibility of its leading map. -/
open KoszulModel (Plain smithD)
namespace Tail
variable {T : Palette k I} {μ : List T.S → Letters k T.S} {b : I → MvPowerSeries I k}

abbrev Equation (T : Palette k I) (μ : List T.S → Letters k T.S) :=
  Native T.g μ (squifferential T μ) (phi T μ)

def Smith33 (T : Palette k I) (h : MvPowerSeries I k) : Prop :=
  ∀ μ : List T.S → Letters k T.S, μ [] = 0 → T.Super μ → T.Potential μ h → Equation T μ

def Smith35 (T : Palette k I) (h : MvPowerSeries I k) (b : I → MvPowerSeries I k) : Prop :=
  h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^2 → Splits h b →
  (∀ i, constantCoeff (b i) = 0) →
  ∀ μ : List T.S → Letters k T.S, μ [] = 0 → T.Super μ → T.Potential μ h →
    ∃ u : Gauge b (squifferential T μ), Graph.Corrects T u.c

theorem actual {h : MvPowerSeries I k} (a : Smith33 T h) (r : Smith35 T h b) :
    Graph.AtOrigin T h b := by
  intro hm hb hc μ z f p
  obtain ⟨u,hu⟩ := r hm hb hc μ z f p
  refine ⟨u.direct (a μ z f p),phi T μ,u.c,hu,origin T μ,?_⟩
  exact fun w _ => u.check _ w

theorem exact_reduction (a : Equation T μ) (u : Gauge b (squifferential T μ))
    (e : Graph.Corrects T u.c) (w : List T.S) (hw : w ≠ []) :
    KoszulModel.SmithPi.reduce k I ((u.direct a).F w) 1 =
      KoszulModel.SmithPi.reduce k I u.c.val (T.encode (μ (w ++ [T.u]))) := by
  have eq : Graph.Conjugated (T:=T) u.c (phi T μ) (u.direct a).F := fun v _ => u.check _ v
  have d : Palette.down k I T.u.val = 1 :=
    (T.evaluation_single _).symm.trans T.evaluation_unit
  rw [e.vacuum eq _ hw]
  have t := origin T μ w hw T.u
  rw [d,T.unit_grade,neg_add_cancel,sign_zero,one_smul] at t
  rw [t]

theorem actual_quasi (a : Equation T μ) (u : Gauge b (squifferential T μ))
    (e : Graph.Corrects T u.c) (hb : ∀ i, constantCoeff (b i) = 0)
    (p : T.RightMinimal μ) : KoszulModel.MatrixQuasi b (u.direct a).F :=
  (e.leading p (origin T μ) (u.direct a) (fun w _ => u.check _ w)).quasi hb p.zero

end Tail

#print axioms Tail.actual
#print axioms Tail.exact_reduction
#print axioms Tail.actual_quasi
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
