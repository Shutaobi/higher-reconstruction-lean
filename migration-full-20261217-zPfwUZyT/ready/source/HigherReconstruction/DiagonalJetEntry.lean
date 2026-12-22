import HigherReconstruction.DiagonalJetKernel
import HigherReconstruction.DiagonalJetBound
import HigherReconstruction.DiagonalJetCoefficients

/-! # The actual matrix-Jacobian formula on cohomology, entry by entry -/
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
local notation "ins" => DiagonalBar.Ordered.insert
variable (z : (source C.ad).bar.cycles (-1)) (v₀ : (source C.ad).bar.cycles 0)

abbrev gen_mem (k : Type*) [Field k] (i : T) : gen k i ∈ central k T :=
  cube_central (Point.mono_single (omitted0 k T) i)

def unitVec (i : T) : (source C.ad).bar.cycles 0 :=
  sectionCycle C.ad (p:=0) (gen_mem k i) (contraction_wt i)

def J (x : (source C.ad).bar.HH (-1)) (i : T) : k :=
  const k I (C.val (0 + -1) ((source C.ad).bar.bracket 0 (-1) ((source C.ad).bar.cls 0 (C.unitVec i)) x))

def V (x : (source C.ad).bar.HH 0) (i : T) : k := lin T (C.val 0 x) i

theorem jac_actual (z : (source C.ad).bar.cycles (-1)) : C.J ((source C.ad).bar.cls (-1) z) = C.jac z := by
  funext i
  change const k I (C.pair (C.unitVec i) z) = _
  have h : C.pair z (C.unitVec i) = C.act z (gen k i) :=
    (C.act_eval z (gen_mem k i) (p:=-1) (s:=0) (contraction_wt i)).symm
  rw [C.swap,h,zero_mul,sign_zero,atom_one,one_smul,map_neg]
  rfl

theorem z_const (z : (source C.ad).bar.cycles (-1)) (hu : u ∈ Ef 1) (hw : wt s u) :
    -(const k I (C.act z u)) = ∑ i : T, lin T u i * C.J ((source C.ad).bar.cls (-1) z) i := by
  have e := const_zero (C.z_bound z hu hw)
  rw [map_add,const_direction] at e
  rw [C.jac_actual,eq_neg_of_add_eq_zero_left e,neg_neg]

theorem val_odd (x : (source C.ad).bar.HH 0) : C.val 0 x ∈ Ef 1 :=
  odd (C.val_mem x) (C.val_wt x)

theorem entry (x : (source C.ad).bar.HH 0) (y : (source C.ad).bar.HH (-1)) (hy : C.val (-1) y ∈ Ef 2) :
    const k I (C.val (0 + -1) ((source C.ad).bar.bracket 0 (-1) x y)) =
       ∑ i : T, C.V x i * C.J y i := by
  obtain ⟨a,rfl⟩ := (source C.ad).bar.cls_surjective 0 x
  obtain ⟨d,rfl⟩ := (source C.ad).bar.cls_surjective (-1) y
  have v := C.v_bound a hy (C.val_wt _)
  change const k I (C.pair a d) = _
  rw [C.evaluated,zero_mul,sign_zero,atom_one,one_smul,map_sub,
    const_zero (Point.decrease em (show 1 ≤ 2 by decide) v),zero_sub]
  exact C.z_const d (C.val_odd _) (C.val_wt _)

#print axioms jac_actual
#print axioms z_const
#print axioms entry
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
