import HigherReconstruction.DiagonalJetActual
import HigherReconstruction.DiagonalJetCancellation
import HigherReconstruction.DiagonalJetFiber

/-!
# §2.5. Simultaneous vanishing for the original coordinates at the twist K_{−W}
The finite exponential is only an intermediate calculation. The conclusion
lives in the honest full endomorphism complex of the chosen factorization.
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
open DiagonalBar.Prism
open Family
set_option maxRecDepth 4500

include C' in
theorem actual_cancel :
    ∃ W : Potential k T, ∀ j : J₀,
      (source C.ad).bar.chi (-1) (C.transform W (-1) (coords C.ad M N hM hN j)) = 0 :=
  (C.actual C' M N hM hN).cancel (C.dimension C' M N hM hN)

include C' in
theorem actual_fiber :
    ∃ W : Potential k T, ∀ (j : J₀) (z : Relative (twistOdd C.ad W.order W.weight) (-1)),
      Extends z (coords C.ad M N hM hN j) →
      DiagonalClasses.cls ((deform C.ad W.order W.weight).full (-1) (-1)) (-1+1)
        (atMatrix (deform C.ad W.order W.weight) C.ad (-1) ((source C.ad).bar.empty (-1) (fiber z true (-1)))) = 0 := by
  obtain ⟨W,h⟩ := C.actual_cancel C' M N hM hN
  exact ⟨W,fun j z e => C.fiber_zero W z _ e (h j)⟩

include C' in
theorem actual_homotopies (morita : RelativeMorita C.ad) :
    ∃ W : Potential k T,
      (∀ i j : Bool, DiagonalTower.Quasi ((deform C.ad W.order W.weight).includeP i j)) ∧
      (∀ s t : k, DiagonalTower.Quasi ((deform C.ad W.order W.weight).inclusion s t)) ∧
      ∀ j : J₀, ∃ z : Relative (twistOdd C.ad W.order W.weight) (-1),
        Extends z (coords C.ad M N hM hN j) ∧
        (∀ t : k, (source C.ad).bar.cls (-1) (fiber z false t) = coords C.ad M N hM hN j) ∧
        ∃ H : ordinary k I, wt (-1) H ∧
          (deform C.ad W.order W.weight).df (-1) (-1) H =
            realize k T ((source C.ad).bar.empty (-1) (fiber z true (-1))).val := by
  obtain ⟨W,h⟩ := C.actual_cancel C' M N hM hN
  have g := (deform C.ad W.order W.weight).all_four
  refine ⟨W,g.1,g.2,fun j => ?_⟩
  obtain ⟨z,e,f⟩ := extension C.ad W.order W.weight morita (coords C.ad M N hM hN j)
  exact ⟨z,e,f,C.fiber_null W z _ e (h j)⟩

#print axioms actual_cancel
#print axioms actual_fiber
#print axioms actual_homotopies
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
