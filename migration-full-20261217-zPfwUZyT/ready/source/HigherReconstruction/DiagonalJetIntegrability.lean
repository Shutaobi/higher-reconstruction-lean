import HigherReconstruction.DiagonalJetTaylor
import HigherReconstruction.DiagonalJetNormalize

/-!
# The compatibility equations forced by commuting Hochschild coordinates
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
set_option maxRecDepth 4000
variable (W : Potential k T)

theorem compatible {x y : (source C.ad).bar.HH (-1)} (hxy : (source C.ad).bar.bracket (-1) (-1) x y = 0)
    (hx : C.val (-1) x ∈ Ef m) (hy : C.val (-1) y ∈ Ef m) :
    direction (C.J x) (C.val (-1) y) + direction (C.J y) (C.val (-1) x) ∈ Ef m := by
  obtain ⟨a,rfl⟩ := (source C.ad).bar.cls_surjective (-1) x
  obtain ⟨b,rfl⟩ := (source C.ad).bar.cls_surjective (-1) y
  have t : C.pair a b = 0 := by rw [pair_bracket,hxy,map_zero]
  rw [C.evaluated,show (-1:ℤ)*(-1)=1 by decide,sign_one,atom_neg_smul,atom_one,one_smul,
    sub_neg_eq_add] at t
  have r := Submodule.add_mem _ (C.z_bound a hy (C.val_wt _)) (C.z_bound b hx (C.val_wt _))
  rw [add_add_add_comm,t,zero_add] at r
  rw [C.jac_actual,C.jac_actual]
  exact r

theorem preserve_commute {x y : (source C.ad).bar.HH (-1)} (hxy : (source C.ad).bar.bracket (-1) (-1) x y = 0) :
    (source C.ad).bar.bracket (-1) (-1) (C.transform W (-1) x) (C.transform W (-1) y) = 0 := by
  rw [← C.transform_bracket,hxy,map_zero]

variable {J₀ : Type v} [DecidableEq J₀] {U : Finset J₀}
namespace System
variable {C : Chart T b} (R : C.System U)

def moved (W : Potential k T) (i : T) : (source C.ad).bar.HH (-1) := C.transform W (-1) (R.normalized i)

theorem next_unit (e : Fintype.card U = Fintype.card T) (i : T) (x : End k I) :
    direction (C.J (R.moved W i)) x = del k i x := by
  rw [moved,C.transform_jac]
  exact direction_unit _ _ (R.normalized_jac e i) _

theorem next_ok (e : Fintype.card U = Fintype.card T)
    (h : ∀ i, C.val (-1) (R.moved W i) ∈ Ef m) (i j : T) :
    del k j (C.val (-1) (R.moved W i)) + del k i (C.val (-1) (R.moved W j)) ∈ Ef m := by
  have c := C.compatible (C.preserve_commute W (R.normalized_commute j i)) (h j) (h i)
  rw [← R.next_unit W e j,← R.next_unit W e i]
  exact c

theorem detect_all (e : Fintype.card U = Fintype.card T)
    (h : ∀ i, C.val (-1) (R.moved W i) = 0) (j : J₀)
    (t : C.val (-1) (C.transform W (-1) (R.z j)) ∈ Ef m) (i : T) :
    del k i (C.val (-1) (C.transform W (-1) (R.z j))) ∈ Ef m := by
  have a := h i
  unfold moved at a
  have r := C.compatible (C.preserve_commute W (R.normalized_all i j))
    (a ▸ (Submodule.zero_mem (Ef m))) t
  rw [a,map_zero,add_zero] at r
  rw [← R.next_unit W e i]
  exact r

#print axioms Chart.compatible
#print axioms next_unit
#print axioms next_ok
#print axioms detect_all
end System
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
