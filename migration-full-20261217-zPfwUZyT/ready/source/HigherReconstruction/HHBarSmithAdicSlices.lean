import HigherReconstruction.HHBarSmithPiDetect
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
/-! Formal-degree slices on the original endomorphisms, with no
completion of the free module or of the coefficient ring. -/
def build (A : Matrix (Leg I) (Leg I) (P k I)) : Plain k I :=
  (LinearMap.toMatrixAlgEquiv (exteriorPiBasis (P k I) I)).symm A

theorem entry (A : Matrix (Leg I) (Leg I) (P k I)) (i j : Leg I) :
    coeffs (build A) i j = A i j := by
  rw [coeffs,← LinearMap.toMatrixAlgEquiv_apply,build,AlgEquiv.apply_symm_apply]

theorem add_entry (t u : Plain k I) (i j : Leg I) :
    coeffs (t+u) i j = coeffs t i j + coeffs u i j := by
  simp only [coeffs,LinearMap.add_apply,map_add,Finsupp.add_apply]

theorem sub_entry (t u : Plain k I) (i j : Leg I) :
    coeffs (t-u) i j = coeffs t i j - coeffs u i j := by
  simp only [coeffs,LinearMap.sub_apply,map_sub,Finsupp.sub_apply]

theorem zero_entry (i j : Leg I) :
    coeffs (0:Plain k I) i j = 0 := by simp [coeffs]

def cut (n : ℕ) : Plain k I →+ Plain k I where
  toFun x := build (fun i j => homogeneousComponent n (coeffs x i j))
  map_zero' := by
    apply coeffs_ext
    intro i j
    rw [entry,zero_entry,map_zero]
  map_add' x y := by
    apply coeffs_ext
    intro i j
    rw [add_entry,entry,entry,entry,add_entry,map_add]

theorem cut_entry (n : ℕ) (t : Plain k I) (i j : Leg I) :
    coeffs (cut n t) i j = homogeneousComponent n (coeffs t i j) :=
  entry _ i j

theorem cut_parity (n : ℕ) (t : Plain k I) : cut n (parity t) = parity (cut n t) := by
  apply coeffs_ext
  intro i j
  rw [cut_entry,coeffs_parity,twist_map,twist_map,coeffs_parity,cut_entry]

theorem cut_twice (n : ℕ) (t : Plain k I) : cut n (cut n t) = cut n t := by
  apply coeffs_ext
  intro i j
  rw [cut_entry,cut_entry]
  exact (isHomogeneous_iff_eq_homogeneousComponent.mp
    (isHomogeneous_homogeneousComponent _ _)).symm

theorem ext (e : ∀ n : ℕ, cut n t = cut n u) : t = u := by
  apply coeffs_ext
  intro i j
  apply MvPowerSeries.ext
  intro α
  have h := congrArg (fun x : Plain k I => coeff α (coeffs x i j)) (e α.degree)
  simpa only [cut_entry,coeff_homogeneousComponent,if_pos rfl] using h

#print axioms cut_parity
#print axioms cut_twice
#print axioms ext
end SmithAdic
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
