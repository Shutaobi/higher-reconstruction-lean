import HigherReconstruction.DiagonalJetMatrix

/-! # Coefficient and Jacobian linearity on the full Hochschild classes -/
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

theorem val_smul (x : (source C.ad).bar.HH p) (d : k) :
    C.val p (d • x) = atom d • C.val p x := by
  obtain ⟨z,rfl⟩ := (source C.ad).bar.cls_surjective p x
  rw [← map_smul,C.val_eq,C.val_eq,DiagonalBar.symbol,
    DiagonalBar.symbol,Submodule.coe_smul_of_tower,LinearMap.comp_smul,sample_smul]

def take0 (p : ℤ) : (source C.ad).bar.HH p →ₗ[k] k where
  toFun x := const k I (C.val p x)
  map_add' x y := by rw [map_add,map_add]
  map_smul' c x := by rw [C.val_smul,const_smul];rfl

def jfun (i : T) : (source C.ad).bar.HH (-1) →ₗ[k] k :=
  (C.take0 (0 + -1)).comp ((source C.ad).bar.bider 0 (-1) ((source C.ad).bar.cls 0 (C.unitVec i)))

theorem jfun_val (i : T) (x : (source C.ad).bar.HH (-1)) : C.jfun i x = C.J x i := rfl

theorem order_sum {A : Type*} [Fintype A] (m : ℕ)
    (x : A → (source C.ad).bar.HH p) (c : A → k) (h : ∀ i, C.val p (x i) ∈ Ef m) :
    C.val p (∑ i, c i • x i) ∈ Ef m := by
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [C.val_smul]
  exact Submodule.smul_mem _ _ (h i)

#print axioms val_smul
#print axioms jfun_val
#print axioms order_sum
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
