import HigherReconstruction.DiagonalJetPrimitive
import HigherReconstruction.DiagonalJetIntegrability

/-!
# One twist simultaneously annihilates all the pulled-back coordinates
A single potential at each stage is the sum of all previous corrections.
The induction takes place on actual HH, not on formal symbols or associated
graded classes. No choice of leading degree and no positive rank required.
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
variable {J₀ : Type v} [DecidableEq J₀] {U : Finset J₀}
namespace System
variable {C : Chart T b} (R : C.System U)
set_option maxRecDepth 4500

theorem improved (e : Fintype.card U = Fintype.card T) (W : Potential k T)
    (hm : 2 ≤ m) (h : ∀ i, C.val (-1) (R.moved W i) ∈ Ef m) :
    ∃ V : Potential k T, V.op ∈ Ef (m+1) ∧
      ∀ i, C.val (-1) (R.moved (V+W) i) ∈ Ef (m+1) := by
  have w (i : T) : wt 0 (C.val (-1) (R.moved W i)) := by
    have a := C.val_wt (R.moved W i)
    rwa [neg_add_cancel] at a
  obtain ⟨V,t,r⟩ := solve hm h w (R.next_ok W e h)
  refine ⟨V,t,?_⟩
  intro i
  have a := C.transform_leading V t (R.moved W i)
  rw [R.next_unit W e,← neg_sub (del k i V.op),sub_neg_eq_add] at a
  have b := Submodule.sub_mem _ a (r i)
  rw [add_sub_cancel_right] at b
  rw [moved,C.transform_add]
  exact b

theorem ascend (e : Fintype.card U = Fintype.card T) (n : ℕ) :
    ∃ W : Potential k T, ∀ i, C.val (-1) (R.moved W i) ∈ Ef (n+2) := by
  induction n with
  | zero =>
    refine ⟨0,fun i => ?_⟩
    rw [moved,C.transform_zero]
    exact R.normalized_order i
  | succ n ih =>
    obtain ⟨W,h⟩ := ih
    obtain ⟨V,_,t⟩ := R.improved e W (by omega) h
    exact ⟨V+W,t⟩

theorem residual (e : Fintype.card U = Fintype.card T) (W : Potential k T)
    (h : ∀ i, C.val (-1) (R.moved W i) = 0) (j : J₀) (n : ℕ) :
    C.val (-1) (C.transform W (-1) (R.z j)) ∈ Ef (n+2) := by
  induction n with
  | zero => exact C.transform_order W (R.vanish j)
  | succ n ih => exact detect ih (by omega) (R.detect_all W e h j ih)

theorem vanishing (e : Fintype.card U = Fintype.card T) :
    ∃ W : Potential k T, ∀ j, C.val (-1) (C.transform W (-1) (R.z j)) = 0 := by
  obtain ⟨W,t⟩ := R.ascend e (Fintype.card T)
  have h (i : T) : C.val (-1) (R.moved W i) = 0 :=
    Point.end_filtration em (by omega) (t i)
  exact ⟨W,fun j => Point.end_filtration em (by omega) (R.residual e W h j (Fintype.card T))⟩

theorem cancel (e : Fintype.card U = Fintype.card T) :
    ∃ W : Potential k T, ∀ j, (source C.ad).bar.chi (-1) (C.transform W (-1) (R.z j)) = 0 := by
  obtain ⟨W,h⟩ := R.vanishing e
  refine ⟨W,fun j => ?_⟩
  apply atOrigin_injective C.ad C.clean (-1)
  rw [map_zero]
  exact h j

theorem keep_dual (e : Fintype.card U = Fintype.card T) (W : Potential k T) (i j : T) :
    (source C.ad).bar.bracket 0 (-1) (C.transform W 0 (R.velocity i)) (R.moved W j) =
      if i=j then strictOne C.ad else 0 := by
  rw [moved,← C.transform_bracket,R.normalized_dual e]
  split
  · exact C.transform_fixed W _ ⟨centralLetter (one_mem (central k T)) (one_weight k I),rfl⟩
  · exact map_zero _

#print axioms improved
#print axioms ascend
#print axioms residual
#print axioms vanishing
#print axioms cancel
#print axioms keep_dual
end System
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
