import HigherReconstruction.DiagonalJetEntry
import HigherReconstruction.DiagonalJetLinear
import HigherReconstruction.DiagonalJetRank

/-!
# VJ=1, including empty index sets and arbitrary ambient codimensions.
The input classes are the full Hochschild classes (not matrices of leading
terms). Their Jacobian, linear coefficients and rank inequality are derived.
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

structure System (U : Finset J₀) where
  z : J₀ → (source C.ad).bar.HH (-1)
  v : U → (source C.ad).bar.HH 0
  commute : ∀ i j, (source C.ad).bar.bracket (-1) (-1) (z i) (z j) = 0
  dual : ∀ (j : U) (i : J₀), (source C.ad).bar.bracket 0 (-1) (v j) (z i) =
    if j.val=i then strictOne C.ad else 0
  nil : ∀ i, IsNilpotent (C.val (-1) (z i))

namespace System
variable {C : Chart T b} (R : C.System U)

def jm : Matrix T U k := fun i j => C.J (R.z j.val) i
def vm : Matrix U T k := fun i j => C.V (R.v i) j

theorem vanish (i : J₀) : C.val (-1) (R.z i) ∈ Ef 2 := by
  have w := C.val_wt (R.z i)
  rw [neg_add_cancel] at w
  exact nil_order (C.val_mem _) w (R.nil i)

theorem v_linear (i : U) :
    C.val 0 (R.v i) - ∑ j : T, atom (R.vm i j) • gen k j ∈ Ef 2 :=
  linear_congr (C.val_mem (R.v i)) (C.val_wt (R.v i))

theorem vj : R.vm * R.jm = 1 := by
  apply Matrix.ext
  intro j i
  rw [Matrix.mul_apply,Matrix.one_apply]
  change ∑ t : T, C.V (R.v j) t * C.J (R.z i.val) t = _
  rw [← C.entry _ _ (R.vanish i.val),R.dual]
  by_cases h : j=i
  · subst j; rw [if_pos rfl,if_pos rfl]
    change const k I (C.val (-1) (strictOne C.ad)) = _
    rw [C.val_unit,const_one]
  · rw [if_neg (fun e => h (Subtype.ext e)),if_neg h,map_zero,map_zero]

include R in
theorem rank : Fintype.card U ≤ Fintype.card T := rank_le R.vj

theorem square (e : Fintype.card U = Fintype.card T) : R.jm * R.vm = 1 :=
  mul_reverse R.vj e

#print axioms vanish
#print axioms v_linear
#print axioms vj
#print axioms rank
#print axioms square
end System
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
