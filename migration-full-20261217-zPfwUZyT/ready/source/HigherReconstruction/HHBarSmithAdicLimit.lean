import HigherReconstruction.HHBarSmithAdicOrder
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


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
namespace SmithAdic
open scoped Classical
open SmithPi (reduce reduce_entry)
variable {t u v a : Plain k I} {m n p q : ℕ} {f g : P k I}
/-! Pointwise coefficient limit. We only evaluate the entry for α
at the finite index |α|. Its independence of all larger indices
follows from the actual order estimate, not ha compactness input. -/
def limit (f : ℕ → Plain k I) : Plain k I :=
  build (fun i j α => coeff α (coeffs (f α.degree) i j))

theorem limit_cut (f : ℕ → Plain k I) (p : ℕ) : cut p (limit f) = cut p (f p) := by
  apply coeffs_ext
  intro i j
  apply MvPowerSeries.ext
  intro α
  rw [cut_entry,cut_entry,coeff_homogeneousComponent,coeff_homogeneousComponent]
  split
  · next h =>
    rw [limit,entry,coeff_apply]
    simp only [h]
  · rfl

def Approx (f : ℕ → Plain k I) : Prop := ∀ n, High (n+1) (f (n+1) - f n)

namespace Approx
variable {f : ℕ → Plain k I} (ha : Approx f)
include ha

theorem stable (e : p ≤ q) : cut p (f q) = cut p (f p) := by
  induction q, e using Nat.le_induction with
  | base => rfl
  | succ q h ih =>
    have x := ha q p (by omega)
    rw [map_sub,sub_eq_zero] at x
    exact x.trans ih

theorem difference (n : ℕ) : High (n+1) (limit f - f n) := by
  intro p hp
  rw [map_sub,limit_cut,ha.stable (show p ≤ n by omega),sub_self]

theorem origin (h : f 0 = 1) : reduce k I (limit f) = 1 := by
  have x := (ha.difference 0).origin
  rw [map_sub,h,map_one,sub_eq_zero] at x
  exact x

omit ha in
theorem even (e : ∀ n, parity (f n) = f n) : parity (limit f) = limit f := by
  apply SmithAdic.ext
  intro n
  rw [cut_parity,limit_cut,← cut_parity,e]

end Approx
#print axioms limit_cut
#print axioms Approx.difference
#print axioms Approx.even
end SmithAdic
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
