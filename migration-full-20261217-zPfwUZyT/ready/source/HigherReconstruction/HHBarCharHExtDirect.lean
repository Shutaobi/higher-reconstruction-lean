import HigherReconstruction.HHBarCharHExtGrade
import Mathlib.Algebra.DirectSum.Module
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

theorem decompose (x : Exterior k I) : x ∈ ⨆ n, piece k I n := by
  refine Residual.axes (fun z => z ∈ ⨆ n,piece k I n) ?_ ?_ ?_ ?_ x
  · exact (le_iSup (piece k I) 0) piece_one
  · intro u v h g;exact Submodule.add_mem _ h g
  · intro a u h
    refine Submodule.iSup_induction (piece k I)
      (motive:=fun y => a • y ∈ ⨆ n,piece k I n) h ?_ ?_ ?_
    · intro n y hy
      refine AddMonoidAlgebra.induction_linear (p:=fun t => t • y ∈ ⨆ n,piece k I n) a ?_ ?_ ?_
      · dsimp only;rw [zero_smul];exact Submodule.zero_mem _
      · intro v w hv hw;rw [add_smul];exact Submodule.add_mem _ hv hw
      · intro d t
        rw [Algebra.smul_def]
        exact (le_iSup (piece k I) (2*d+n))
          (piece_mul (piece_laurent (Mono.single t d rfl)) hy)
    · dsimp only;rw [smul_zero];exact Submodule.zero_mem _
    · intro v w hv hw;rw [smul_add];exact Submodule.add_mem _ hv hw
  · intro i u h
    refine Submodule.iSup_induction (piece k I)
      (motive:=fun y => theta k i*y ∈ ⨆ n,piece k I n) h ?_ ?_ ?_
    · intro n y hy
      exact (le_iSup (piece k I) (1+n)) (piece_mul (theta_one i) hy)
    · dsimp only;rw [mul_zero];exact Submodule.zero_mem _
    · intro v w hv hw;rw [mul_add];exact Submodule.add_mem _ hv hw

def miss (n : ℤ) (x : Exterior k I) : Prop :=
  ∀ i j : Leg I, ∀ t : ℤ, 2*t = n + len I i - len I j → coeffs (reg k I x) i j t = 0

theorem miss_other {x : Exterior k I} (h : x ∈ piece k I p) (e : p≠n) : miss n x := by
  intro i j t g
  exact (show wt p (reg k I x) from h) i j t (by unfold len at g;omega)

theorem miss_zero : miss n (0:Exterior k I) := by
  intro i j t _
  rw [map_zero]
  simp [coeffs]

theorem miss_add {x y : Exterior k I} (h : miss n x) (g : miss n y) : miss n (x+y) := by
  intro i j t e
  rw [map_add]
  change coeffs (reg k I x + reg k I y) i j t = 0
  have f : coeffs (reg k I x + reg k I y) i j =
      coeffs (reg k I x) i j + coeffs (reg k I y) i j := by
    simp only [coeffs,LinearMap.add_apply,map_add,Finsupp.add_apply]
  rw [f]
  change coeffs (reg k I x) i j t + coeffs (reg k I y) i j t = 0
  rw [h i j t e,g i j t e,zero_add]

theorem no_overlap {x : Exterior k I} (h : x ∈ piece k I n) (g : miss n x) : x=0 := by
  apply show Function.Injective (reg k I) from faithful
  rw [map_zero]
  apply coeffs_ext
  intro i j
  apply AddMonoidAlgebra.ext
  intro t
  have z : coeffs (0 : DiagonalMixed.End k I) i j t = 0 := by simp [coeffs]
  rw [z]
  by_cases e : 2*t = n + len I i - len I j
  · exact g i j t e
  · exact (show wt n (reg k I x) from h) i j t e

theorem independent : iSupIndep (piece k I) := by
  intro n
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  apply no_overlap hx
  refine Submodule.iSup_induction (fun p => ⨆ (_ : p≠n), piece k I p)
    (motive:=miss n) hy ?_ miss_zero (fun _ _ => miss_add)
  intro p z hz
  exact Submodule.iSup_induction (fun _ : p≠n => piece k I p)
    (motive:=miss n) hz (fun e _ h => miss_other h e) miss_zero (fun _ _ => miss_add)

#print axioms decompose
#print axioms independent
theorem internal : DirectSum.IsInternal (piece k I) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨independent,top_unique ?_⟩
  exact fun z _ => decompose z

#print axioms internal
end HExt
end HigherReconstruction.Characteristic.K
