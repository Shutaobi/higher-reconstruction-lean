import HigherReconstruction.DiagonalCrossAmbient
import HigherReconstruction.DiagonalTargetScalar
import HigherReconstruction.DiagonalTargetRetract

/-!
# From one simultaneous twist to an actual finite retraction through the target point

A model specifies the action of the ambient scalars on the chosen
target representative, not null homotopies or a splitting.  Existence
of a minimal representative in the enhancement remains a separate step.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T
open DiagonalBar (Co symbol)
open DiagonalBar.Ordered (exacts insert_symbol homotopy_exact)
variable [CharZero k] {x y : L k T} {r t : ℤ} {f : Co k (Index k T)}
namespace Chart
variable (C : Chart T b)
variable {J₀ : Type v} [Fintype J₀] [DecidableEq J₀] {U : Finset J₀}
open GeneratorAction Keller
open Keller.Restriction
universe c d
variable {D₀ : Type c} [CategoryTheory.Category.{d} D₀] [CategoryTheory.Preadditive D₀]
  {D : Triangles D₀} {X Y : D₀} {A : Ambient k D}
  {b' : J₀ → P k J₀} (C' : Chart U b') (M : Restriction A b X) (N : Restriction A b' Y)
  (hM : Keller46 M) (hN : Keller46 N)
open DiagonalBar.Crossing.Two (Cocycle)
set_option maxRecDepth 4500


open PointRecovery

structure TargetModel (C' : Chart U b') (N : Restriction A b' Y) (s : Scalars N) (L₀ : D₀) where
  V : Probe (DiagonalPowerBoxes.R k J₀) (PointRecovery.curvature C'.F)
  identify : DiagonalClasses.H (PointRecovery.Maps V V) 0 ≃+ CategoryTheory.End L₀
  scalar : ∀ i, identify (scalarH V i) = (A.action (s.scalar i)).value L₀

theorem TargetModel.nulls {s : Scalars N} {L₀ : D₀} (P : TargetModel C' N s L₀)
    (hs : ∀ i, (A.action (s.scalar i)).value L₀ = 0) : NullAt P.V := by
  apply nullAt_of_class
  intro i
  apply P.identify.injective
  rw [P.scalar,hs,map_zero]

include hM hN in
theorem target_add (s : Scalars N) :
    ∃ W : Potential k T, ∀ (L₀ : D₀), PairRestriction C M W L₀ →
      ∀ P : TargetModel C' N s L₀, PointRecovery.Minimal P.V → Retracts P.V (PointRecovery.point C'.hb) := by
  obtain ⟨V,h⟩ := C.scalar_vanishing C' M N hM hN s
  refine ⟨V,fun L₀ P₀ P hP => ?_⟩
  exact target_retract C'.hb P.V C'.clean.2 hP (TargetModel.nulls C' N P (h L₀ P₀))

#print axioms TargetModel.nulls
#print axioms target_add
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
