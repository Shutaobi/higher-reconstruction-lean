import HigherReconstruction.HHBarCharLayers
import HigherReconstruction.HHBarCharOrderedHomotopy

/-! Actions of filtered strict elements and one adjacent-product step. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar


open DiagonalBar (Co symbol)
open DiagonalBar.Ordered (exacts shifted_exact insert_symbol insert_apply)
variable [CharZero k] (ad : Adapted T b)
variable {m n l : ℕ} {r s t : ℤ} {a c : L k T} {f : Co k (Index k T)}
set_option maxHeartbeats 1400000

namespace O
open DiagonalBar.Ordered

theorem weaken (h : m ≤ n) : layer ad n p ≤ layer ad m p := by
  refine sup_le (boundaries_le ad _ _) (Submodule.span_le.mpr ?_)
  rintro _ ⟨s,q,rfl,a,ha,z,rfl⟩
  exact generate ad (ha.decrease h) z

theorem multiply (ha : Carries m s a) (hf : f ∈ layer ad n p) :
    ((source ad).mul a).comp f ∈ layer ad (m+n) (s+1+p) := by
  obtain ⟨e,he,v,hv,rfl⟩ := Submodule.mem_sup.mp hf
  rw [LinearMap.comp_add]
  apply Submodule.add_mem
  · exact boundaries_le ad _ _ (shifted_exact (ha.strict ad) he)
  clear hf he e
  induction hv using Submodule.span_induction with
  | zero => rw [LinearMap.comp_zero]; exact Submodule.zero_mem _
  | add u v _ _ h j => rw [LinearMap.comp_add]; exact Submodule.add_mem _ h j
  | smul t v _ h => rw [LinearMap.comp_smul]; exact Submodule.smul_mem _ _ h
  | mem f h =>
    obtain ⟨t,q,rfl,c,hc,z,rfl⟩ := h
    have e : ((source ad).mul a).comp (((source ad).mul c).comp (symbol z)) =
        ((source ad).mul ((source ad).mul a c)).comp (symbol z) :=
      LinearMap.ext fun w => ((source ad).assoc a c _).symm
    rw [e,show s+1+(t+1+q)=s+t+1+1+q by omega]
    exact generate ad (ha.mul ad hc) z

theorem step (z : (source ad).bar.cycles p) (ha : Carries 1 0 a) (hc : Carries m s c)
    (h : DiagonalBar.Ordered.insert g s c (symbol z) ∈ layer ad (m-1) (p+s)) :
    DiagonalBar.Ordered.insert g (s+1) ((source ad).mul a c) (symbol z) ∈ layer ad m (p+(s+1)) := by
  apply member (ha.strict ad) (hc.strict ad)
  · rw [add_assoc];exact boundaries_le ad _ _
  · have e := multiply ad ha h
    rw [show (0:ℤ)+1+(p+s)=p+(s+1) by omega] at e
    exact weaken ad (by omega) e
  · rw [insert_symbol z (ha.strict ad),show p+(s+1)=s+1+(p+0) by omega]
    exact generate ad hc _

end O
#print axioms O.multiply
#print axioms O.step
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
