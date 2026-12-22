import HigherReconstruction.HHBarKoszulBasis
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
/-! The choice of representatives is not merely a parity count:
read/write are mutually inverse on those representatives. -/

theorem coords_grade (n : ℤ) (t : Pair k I) :
    coords k I t ∈ Bucket k false g (n-1) ↔
      (n % 2 = 0 → t.2 = 0) ∧ (n % 2 ≠ 0 → t.1 = 0) := by
  rw [Unfold.bucket_iff]
  unfold coords
  constructor
  · intro h
    constructor
    · intro he
      apply (Module.Free.chooseBasis k (Cell k I 1)).repr.injective
      rw [map_zero]
      ext i
      by_contra hn
      have e := h (.inr i) (Finsupp.mem_support_iff.mpr (by
        rw [Module.Basis.prod_repr_inr]; exact hn))
      simp only [g, Unfold.step, Int.ModEq] at e
      omega
    · intro he
      apply (Module.Free.chooseBasis k (Cell k I 0)).repr.injective
      rw [map_zero]
      ext i
      by_contra hn
      have e := h (.inl i) (Finsupp.mem_support_iff.mpr (by
        rw [Module.Basis.prod_repr_inl]; exact hn))
      simp only [g, Unfold.step, Int.ModEq] at e
      omega
  · rintro ⟨he,ho⟩ (i|i) hi
    · rw [Finsupp.mem_support_iff,Module.Basis.prod_repr_inl] at hi
      have hn : n%2=0 := by
        by_contra t
        rw [ho t,map_zero] at hi
        exact hi rfl
      simp only [g, Unfold.step,Int.ModEq]
      omega
    · rw [Finsupp.mem_support_iff,Module.Basis.prod_repr_inr] at hi
      have hn : n%2≠0 := by
        intro t
        rw [he t,map_zero] at hi
        exact hi rfl
      simp only [g, Unfold.step,Int.ModEq]
      omega

theorem write_grade (hx : wt n x) : write n x hx ∈ Bucket k false g (n-1) := by
  rw [write,coords_grade]
  constructor <;> intro h <;> simp [compress,h]

theorem read_zero (hx : wt n x) (e : q%2 ≠ n%2) : read k I q (write n x hx) = 0 := by
  change uPow k I (q/2) • cellAt q ((coords k I).symm (coords k I (compress n x hx))) = 0
  rw [LinearEquiv.symm_apply_apply]
  by_cases he : n % 2 = 0
  · simp [compress,cellAt,he,show q%2≠0 by omega]
  · simp [compress,cellAt,he,show q%2=0 by omega]

theorem read_shift (p : ℤ) (z : Letters k (Label k I)) :
    read k I (2*p+n) z = uPow k I p • read k I n z := by
  change uPow k I ((2*p+n)/2) • cellAt (2*p+n) ((coords k I).symm z) =
    uPow k I p • uPow k I (n/2) • cellAt n ((coords k I).symm z)
  rw [period_smul, show (2*p+n)/2 = p+n/2 by omega, cellAt,cellAt,
    show (2*p+n)%2=n%2 by omega]

#print axioms coords_grade
#print axioms write_grade
#print axioms read_shift
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
