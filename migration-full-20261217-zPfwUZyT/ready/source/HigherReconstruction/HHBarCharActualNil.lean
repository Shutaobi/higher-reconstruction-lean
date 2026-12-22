import HigherReconstruction.HHBarCharLayerWord
import HigherReconstruction.HHBarCharFiberExp

/-!
Uniform nilpotence of ad_W on the full Hochschild complex modulo
boundaries. W is an actual degree-one cubic in the omitted directions.
Neither the Gerstenhaber product nor its derivation identities are
assumed: Ordered.homotopy proves precisely the needed relation.
-/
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
open DiagonalBar.Ordered (insert_symbol insert_exact insert_add insert_zero)
local notation "ins" => DiagonalBar.Ordered.insert
variable {u : End k I}


theorem raise_two (ha : Carries 3 0 a) (hf : f ∈ layer ad m p) :
    ins g 0 a f ∈ layer ad (m+2) p := by
  obtain ⟨e,he,v,hv,rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  apply Submodule.add_mem
  · apply boundaries_le
    simpa only [add_zero] using insert_exact (ha.strict ad) he
  clear hf he e
  induction hv using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ h j => rw [map_add]; exact Submodule.add_mem _ h j
  | smul t v _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem f h =>
    obtain ⟨s,q,rfl,b,hb,z,rfl⟩ := h
    have h2 : ins g 0 a (symbol z) ∈ layer ad 2 q := by
      simpa only [add_zero] using insert_reaches ad z ha
    have e : ins g 0 a (((source ad).mul b).comp (symbol z)) =
        ((source ad).mul b).comp (ins g 0 a (symbol z)) := by
      rw [insert_apply,insert_apply]; exact LinearMap.ext (fun _ => rfl)
    rw [e]
    exact multiply ad (a:=b) (s:=s) (p:=q) (m:=m) (n:=2)
      (f:=ins g 0 a (symbol z)) hb h2

open DiagonalBar.Prism
variable (hu : u ∈ Point.E (omitted0 k T) 3) (hw : wt 1 u)

theorem carries_twist : Carries 3 0 (twistOdd ad hu hw).x :=
  ⟨u,hu,hw,twistMatrix ad hu hw⟩

theorem iterate_layer (z : (source ad).bar.cycles p) (n : ℕ) :
    symbol ((⇑((source ad).bar.chainAd (twistOdd ad hu hw).cycle p))^[n] z) ∈
      layer ad (n*2) p := by
  induction n with
  | zero => exact include_zero ad z
  | succ n h =>
    rw [Function.iterate_succ_apply',DiagonalBar.Ordered.chainAd_symbol,Nat.succ_mul]
    exact Submodule.neg_mem _ (raise_two ad (carries_twist ad hu hw) h)

theorem cubic_expires : (source ad).bar.Expires (Fintype.card T) (twistOdd ad hu hw).cycle := by
  intro p x n hn
  obtain ⟨z,rfl⟩ := (source ad).bar.cls_surjective p x
  rw [AlgebraBar.ad_iterate,← DiagonalBar.Ordered.symbol_exact]
  exact too_far ad hn p (iterate_layer ad hu hw z n)

theorem cube_exp (z : DiagonalBar.Prism.Relative (twistOdd ad hu hw) p) (x : (source ad).bar.HH p)
    (ext : Extends z x) (t : k) :
    (source ad).bar.chi p ((source ad).bar.cls p (fiber z true t)) =
      (source ad).bar.chi p ((source ad).bar.expAt (Fintype.card T)
        (twistOdd ad hu hw).cycle x t) :=
  fiber_exp z (frame ad).unit ext (cubic_expires ad hu hw) t

end O
#print axioms O.raise_two
#print axioms O.cubic_expires
#print axioms O.cube_exp
#check O.cube_exp
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
