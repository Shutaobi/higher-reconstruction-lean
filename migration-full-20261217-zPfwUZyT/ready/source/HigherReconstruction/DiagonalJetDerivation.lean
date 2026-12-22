import HigherReconstruction.DiagonalJetAction

/-!
# Signed Leibniz on a first omitted contraction, derived from the actual
two-letter Hochschild homotopy, not supplied by a cup bracket hypothesis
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
omit [CharZero k] in
theorem atom_neg (d : k) : atom (-d) = -atom d := by
  rw [atom,atom,AddMonoidAlgebra.single_neg]

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem atom_neg_smul (d : k) (u : End k I) : atom (-d) • u = -(atom d • u) := by
  rw [atom_neg]
  exact neg_smul (atom d) u

namespace Chart
variable (C : Chart T b)

theorem ordered (z : (source C.ad).bar.cycles p)
    (hx : put g 0 x ∈ (source C.ad).bar.cycles 0) (hy : put g s y ∈ (source C.ad).bar.cycles s)
    (dx : decode k T x = includeC k I u) (dy : decode k T y = includeC k I v) :
    atom (koszulSign k (p+1)) • C.act z (u*v) + u * C.act z v -
        atom (koszulSign k ((p+1)*s)) • (v * C.act z u) = 0 := by
  have d : decode k T ((source C.ad).mul x y) = includeC k I (u*v) := by
    change decode k T (product k T x y) = _
    rw [decode_mul,dx,dy,map_mul]
  have e := C.sample_exact (homotopy_exact hx hy z)
  rw [map_sub,map_add,sample_smul,sample_smul,C.sample_product dx,C.sample_product dy,
    C.act_insert z (s+1) d,C.act_insert z s dy,C.act_insert z 0 dx] at e
  exact e

set_option maxRecDepth 4000 in
theorem order_gen (z : (source C.ad).bar.cycles p) (i : T)
    (hv : v ∈ central k T) (hw : wt (s+1) v) :
    atom (koszulSign k (p+1)) • C.act z (contract (em i)*v) +
      contract (em i) * C.act z v -
        atom (koszulSign k ((p+1)*s)) • (v * C.act z (contract (em i))) = 0 := by
  have hu := cube_central (Point.mono_single em i)
  have hg : wt ((0:ℤ)+1) (contract (em i)) := contraction_wt _
  have hx : put g 0 (centralLetter (p:=0) hu hg) ∈ (source C.ad).bar.cycles 0 :=
    (sectionCycle C.ad (p:=0) hu hg).property
  have hy : put g s (centralLetter (p:=s) hv hw) ∈ (source C.ad).bar.cycles s :=
    (sectionCycle C.ad (p:=s) hv hw).property
  have e := C.ordered z hx hy (decode_center (p:=0) hu hg) (decode_center (p:=s) hv hw)
  exact e

theorem order_z (z : (source C.ad).bar.cycles (-1)) (i : T)
    (hv : v ∈ central k T) (hw : wt (s+1) v) :
    C.act z (contract (em i)*v) =
      v * C.act z (contract (em i)) - contract (em i) * C.act z v := by
  have e := C.order_gen z i hv hw
  rw [neg_add_cancel,zero_mul,sign_zero,atom_one,one_smul,one_smul,sub_eq_zero] at e
  exact eq_sub_of_add_eq e

theorem order_v (z : (source C.ad).bar.cycles 0) (i : T)
    (hv : v ∈ central k T) (hw : wt (s+1) v) :
    C.act z (contract (em i)*v) =
      contract (em i) * C.act z v - atom (koszulSign k s) • (v * C.act z (contract (em i))) := by
  have e := C.order_gen z i hv hw
  rw [← neg_sign,sign_zero,zero_add,one_mul] at e
  rw [atom_neg_smul,atom_one,one_smul,add_sub_assoc,neg_add_eq_zero] at e
  exact e

#print axioms ordered
#print axioms order_z
#print axioms order_v
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
