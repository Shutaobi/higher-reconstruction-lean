import HigherReconstruction.HHBarKoszulDiff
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
/-! Smith's chosen two-periodic minimal-model *arrow* and its all-arity
integer lift. Only the source and target of the local arrow are used.
There is no assumption identifying the two periods of different points. -/

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
variable {A : Type*} {h : A → ℤ} {m : List A → Letters k A}

/-- A local minimal-model quasi-isomorphism to the concrete parity Koszul
endomorphisms. This data is a phase-one named input, not an arbitrary
map to a minimal model of unspecified provenance. -/
structure Point (b : I → P k I) (h : A → ℤ) (m : List A → Letters k A) where
  f : List A → Letters k (Label k I)
  empty : f [] = 0
  grade : Unfold.Parity h g 0 f
  chain : (expand f).comp (insertionBar h m) = (insertionBar g (raw b)).comp (expand f)
  qi : Unfold.LeftQuasi f (raw b)

abbrev graded (k I : Type*) [Field k] [Fintype I] (d : Bool) :=
  Unfold.wt d (g (k:=k) (I:=I))

structure Arrow (b : I → P k I) (d : Bool) (h : A → ℤ) (m : List A → Letters k A) where
  f : List A → Letters k (Label k I × ℤ)
  empty : f [] = 0
  grade : Graded h (graded k I d) f
  chain : (expand f).comp (insertionBar h m) =
    (insertionBar (graded k I d) (operations b d)).comp (expand f)
  qi : ∀ n, Unfold.LevelQuasi h (graded k I d) f (operations b d) n

def Point.unfold (P : Point b h m) (hm : Unfold.Parity h h 1 m) (d : Bool) :
    Arrow b d (Unfold.wt d h) (Unfold.lift d h h 1 m) where
  f := Unfold.lift d h g 0 P.f
  empty := by simp [Unfold.lift,P.empty]
  grade := P.grade.grade d
  chain := P.grade.chain hm (raw_grade b) d P.chain
  qi := P.qi.level P.grade (raw_grade b) d

theorem d_symm (b : I → P k I) (d : Bool) (n : ℤ) (x : (model b d).c.X n) :
    ((dg b d (n+1)).symm ((model b d).c.d n x)).val =
      unary (operations b d) ((dg b d n).symm x).val := by
  obtain ⟨y,hy,he⟩ := true_d b d n ((dg b d n).symm x)
  rw [LinearEquiv.apply_symm_apply] at he
  rw [← he,LinearEquiv.symm_apply_apply,hy]

#print axioms Point.unfold
#print axioms d_symm
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
