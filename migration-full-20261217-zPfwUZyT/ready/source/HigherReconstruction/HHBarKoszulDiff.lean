import HigherReconstruction.HHBarKoszulActual
import HigherReconstruction.HHBarKoszulRaw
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
/-! Recovery of the true differential, in every degree and on both
coefficient summands, directly from the suspended unary operation. -/

variable (b : I → P k I)
theorem write_rep (a : Label k I) :
    write (g a+1) (rep a) (rep_wt a) = Finsupp.single a 1 := by
  let n := g a+1
  have h : Finsupp.single a (1:k) ∈ Bucket k false g (n-1) := by
    unfold n
    rw [add_sub_cancel_right]
    exact Finsupp.single_mem_supported k _ (show g a ≡ g a [ZMOD Unfold.step false] from rfl)
  apply sub_eq_zero.mp
  apply read_vanish_one (n:=n)
  · exact Submodule.sub_mem _ (write_grade (rep_wt a)) h
  · rw [map_sub,read_write]
    exact sub_self _

theorem read_b₁ (n : ℤ) (a : Label k I) :
    read k I (n+1) (b₁ b a) = delta (D b) (read k I n (Finsupp.single a 1)) := by
  rw [← write_rep a, b₁]
  by_cases h : n%2=(g a+1)%2
  · rw [read_same (q:=n+1) (delta_wt b (rep_wt a)) (by omega),
      read_same (q:=n) (rep_wt a) h,map_smul,show n+1-(g a+1+1)=n-(g a+1) by omega]
  · rw [read_zero (q:=n+1) (delta_wt b (rep_wt a)) (by omega),
      read_zero (q:=n) (rep_wt a) h,map_zero]

theorem read_raw (n : ℤ) (x : Letters k (Label k I)) :
    read k I (n+1) (unary (raw b) x) = delta (D b) (read k I n x) := by
  have e : (read k I (n+1)).comp (unary (raw b)) =
      (overK (delta (D b))).comp (read k I n) := by
    apply Finsupp.lhom_ext
    intro a r
    rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by simp,map_smul,map_smul]
    congr 1
    rw [LinearMap.comp_apply,unary_single]
    exact read_b₁ b n a
  exact LinearMap.congr_fun e x

theorem value_raw (d : Bool) (n : ℤ) (x : Letters k (Label k I)) :
    value b d (n+1) (unary (raw b) x) = (model b d).c.d n (value b d n x) := by
  cases d
  · exact Subtype.ext (read_raw b n x)
  · refine Prod.ext (Subtype.ext (read_raw b n x)) (Subtype.ext ?_)
    change read k I (n+1-1) (unary (raw b) x) = delta (D b) (read k I (n-1) x)
    rw [show n+1-1 = n-1+1 by omega, read_raw]

theorem true_d (d : Bool) (n : ℤ) (x : target k I d n) :
    ∃ y : target k I d (n+1), y.val = unary (operations b d) x.val ∧
      dg b d (n+1) y = (model b d).c.d n (dg b d n x) := by
  have e := (raw_grade b).unary_fiber x.property
  rw [show n-1+1 = n+1-1 by omega] at e
  refine ⟨⟨_,e⟩,rfl,?_⟩
  change value b d (n+1) (Unfold.forget (unary (Unfold.lift d g g 1 (raw b)) x.val)) =
    (model b d).c.d n (value b d n (Unfold.forget x.val))
  rw [Unfold.unary_forget, value_raw]

#print axioms write_rep
#print axioms read_raw
#print axioms true_d
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
