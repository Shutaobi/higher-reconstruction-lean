import HigherReconstruction.HHBarCharHExtOddModule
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

namespace Clifford

def absent (n : ℤ) (x : Clifford k I) := miss n x.fst ∧ miss (n-1) x.snd

theorem absent_zero : absent n (0:Clifford k I) := ⟨miss_zero,miss_zero⟩

theorem absent_add {x y : Clifford k I} (h : absent n x) (g : absent n y) :
    absent n (x+y) := ⟨miss_add h.1 g.1,miss_add h.2 g.2⟩

theorem absent_other {x : Clifford k I} (h : x ∈ grade k I p) (e : p≠n) :
    absent n x := ⟨miss_other h.1 e,miss_other h.2 (by omega)⟩

theorem independent : iSupIndep (grade k I) := by
  intro n
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  have h : absent n x := by
    refine Submodule.iSup_induction (fun p => ⨆ (_ : p≠n), grade k I p)
      (motive:=absent n) hy ?_ absent_zero (fun _ _ => absent_add)
    intro p z hz
    exact Submodule.iSup_induction (fun _ : p≠n => grade k I p)
      (motive:=absent n) hz (fun e _ h => absent_other h e) absent_zero (fun _ _ => absent_add)
  exact ext (no_overlap hx.1 h.1) (no_overlap hx.2 h.2)

theorem internal : DirectSum.IsInternal (grade k I) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨independent,top_unique ?_⟩
  exact fun z _ => decompose z

theorem gradeSgn {x : Exterior k I} (hx : x ∈ piece k I n) :
    KoszulWick.sign x ∈ piece k I n := by
  change wt n (reg k I (KoszulWick.sign x))
  rw [reg_sign]
  exact parity_wt _ _ hx

theorem grade_mul {x y : Clifford k I} (hx : x ∈ grade k I p) (hy : y ∈ grade k I q) :
    x*y ∈ grade k I (p+q) := by
  refine ⟨?_,?_⟩
  · rw [fst_mul]
    refine Submodule.add_mem _ (piece_mul hx.1 hy.1) ?_
    rw [Algebra.smul_def]
    have t := piece_mul (piece_laurent (I:=I) (Mono.single (1:k) 1 (show 2*1=(2:ℤ) by decide)))
      (piece_mul hx.2 (gradeSgn hy.2))
    rwa [show (2:ℤ)+(p-1+(q-1))=p+q by omega] at t
  · rw [snd_mul]
    have a := piece_mul hx.1 hy.2
    have b := piece_mul hx.2 (gradeSgn hy.1)
    rw [show p+(q-1)=p+q-1 by omega] at a
    rw [show p-1+q=p+q-1 by omega] at b
    exact Submodule.add_mem _ a b

#print axioms internal
#print axioms grade_mul
end Clifford
end HExt
end HigherReconstruction.Characteristic.K
