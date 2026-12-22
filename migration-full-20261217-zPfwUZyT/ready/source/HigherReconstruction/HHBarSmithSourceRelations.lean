import HigherReconstruction.HHBarSmithSourceFirst
import HigherReconstruction.HHBarSmithSourceParity
import HigherReconstruction.HHBarSmithAdicGauge
import HigherReconstruction.HHBarSmithTailGraph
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

/-! The geometric comparison in the actual deep case. All jets and
all parity constraints of (16) have already been calculated. Smith's
remaining inputs are just d_E² and the signed identity of (15)-(16). -/
namespace Tail
open KoszulModel (Plain)
open KoszulModel.SmithAdic (Starts High gauge corrects)
open HigherReconstruction.Characteristic.Unfold.Smith (suffixAt)
variable {T : Palette k I} {μ : List T.S → Letters k T.S} {b : I → MvPowerSeries I k}
  {h : MvPowerSeries I k}

structure Relations (T : Palette k I) (h : MvPowerSeries I k) (μ : List T.S → Letters k T.S) :
    Prop where
  square : squifferential T μ * squifferential T μ = CompletedDiagonalOperators.scalar h
  chain : ∀ w, ((insertionSites w).map fun p =>
    KoszulModel.evaluate (phi T μ) (suffixAt T.g μ p)).sum =
      ((cuts w).map fun p => vertex (squifferential T μ) (p.map (phi T μ))).sum

namespace Relations
variable (s : T.Super μ) (r : Relations T h μ)
include s r

theorem starts : Starts h (squifferential T μ) :=
  ⟨twist_odd T s.grade,r.square,High.of_origin (residue_d T μ s.minimal),source_linear T s.minimal⟩

theorem equation : Equation T μ :=
  ⟨phi_zero T μ,phi_grade T s.grade,r.chain⟩

theorem local_unit (hb : Splits h b) (d : Deep b) :
    ∃ u : Gauge b (squifferential T μ), KoszulModel.SmithPi.reduce k I u.c.val = 1 :=
  gauge hb d (starts s r)

theorem at_Koszul (hb : Splits h b) (d : Deep b) :
    ∃ (u : Gauge b (squifferential T μ)) (a : KoszulModel.ToKoszul b T.g μ),
      KoszulModel.SmithPi.reduce k I u.c.val = 1 ∧
      ∀ w, a.F w = u.c.val * phi T μ w * (u.c⁻¹).val := by
  obtain ⟨u,e⟩ := local_unit s r hb d
  have q := equation s r
  exact ⟨u,⟨u.direct q,actual_quasi q u (corrects T e) d.clean s.minimal⟩,e,u.check q⟩
end Relations
end Tail

#print axioms Tail.Relations.starts
#print axioms Tail.Relations.equation
#print axioms Tail.Relations.local_unit
#print axioms Tail.Relations.at_Koszul
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
