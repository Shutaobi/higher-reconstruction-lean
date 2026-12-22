import HigherReconstruction.DiagonalJetMatrix
import HigherReconstruction.DiagonalKellerTable

/-!
# §2.5: the actual pulled coordinates have VJ=1 and r=r'

Both inequalities use the same two restrictions in the same category,
in opposite orders. No equality of ranks or input Jacobian is requested.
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

def actual (C' : Chart U b') (M : Restriction A b X) (N : Restriction A b' Y)
    (hM : Keller46 M) (hN : Keller46 N) : C.System U where
  z := coords C.ad M N hM hN
  v := speeds C.ad M N hM hN C'.hb C'.hm
  commute := Keller.Restriction.commute C.ad M hM N hN
  dual := Keller.Restriction.dual C.ad M hM N hN C'.hb C'.hm
  nil := Keller.Restriction.origin_nil C.ad M hM N hN C.clean

include C C' M N hM hN in
theorem dimension : Fintype.card U = Fintype.card T :=
  le_antisymm (C.actual C' M N hM hN).rank (C'.actual C N M hN hM).rank

theorem actual_matrices :
    let R := C.actual C' M N hM hN
    (∀ i, C.val (-1) (R.z i) ∈ Ef 2) ∧
      (∀ i, C.val 0 (R.v i) - ∑ j : T, atom (R.vm i j) • gen k j ∈ Ef 2) ∧
      R.vm * R.jm = 1 ∧ Fintype.card U = Fintype.card T ∧ R.jm * R.vm = 1 := by
  let R := C.actual C' M N hM hN
  have h := C.dimension C' M N hM hN
  exact ⟨R.vanish,R.v_linear,R.vj,h,R.square h⟩

#print axioms actual
#print axioms dimension
#print axioms actual_matrices
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
