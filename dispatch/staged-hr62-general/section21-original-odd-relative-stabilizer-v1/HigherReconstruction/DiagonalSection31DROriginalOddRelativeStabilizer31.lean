import HigherReconstruction.DiagonalSection31DROriginalOddPeriodInsertion31
import HigherReconstruction.DiagonalSection31DROriginalOddRelativeGauge31
import HigherReconstruction.OddRoofAdjusted
import HigherReconstruction.OddRoofCovariance

/-! The relative gauge of the original adjusted arrow stabilizes its
own source.  Its two fixed-period inputs come from the actual network
and the actual transported target, not another choice of gauge. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open Gauge

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I)
variable {f U V : Arrays P}

theorem actualOddRelativeGauge_stabilizes31 (hf : GaugeData P f)
    (h : Intertwines P f U V) (hU : Fixed U) (hV : Fixed V) (x : W P) :
    actualOddRelativeGauge31 P f hf (insertionBar (gr P) U x) =
      insertionBar (gr P) U (actualOddRelativeGauge31 P f hf x) := by
  let s := actualOddPeriodFlip31 P
  let g := actualOddExpandedGaugeIso31 P f hf
  let B := insertionBar (gr P) U
  let C := insertionBar (gr P) V
  have src (z : W P) : s (B z) = B (s z) :=
    LinearMap.congr_fun (fixedOddBar_commutes_period31 P U hU).eq z
  have tgt (z : W P) : s (C z) = C (s z) :=
    LinearMap.congr_fun (fixedOddBar_commutes_period31 P V hV).eq z
  have forward (z : W P) : g (B z) = C (g z) := LinearMap.congr_fun h z
  have backward (z : W P) : g.symm (C z) = B (g.symm z) := by
    apply g.injective
    calc
      g (g.symm (C z)) = C z := g.apply_symm_apply _
      _ = C (g (g.symm z)) := congrArg C (g.apply_symm_apply z).symm
      _ = g (B (g.symm z)) := (forward (g.symm z)).symm
  change g.symm (s (g (s (B x)))) = B (g.symm (s (g (s x))))
  rw [src,forward,tgt,backward]

theorem actualOddRelativeGaugeDeviationCommutes31 (hf : GaugeData P f)
    (h : Intertwines P f U V) (hU : Fixed U) (hV : Fixed V) :
    Commute ((actualOddRelativeGauge31 P f hf).toLinearMap - 1)
      (insertionBar (gr P) U) := by
  let B := insertionBar (gr P) U
  let e := actualOddRelativeGauge31 P f hf
  change (e.toLinearMap - 1) * B = B * (e.toLinearMap - 1)
  apply LinearMap.ext
  intro x
  change e (B x) - B x = B (e x - x)
  rw [map_sub, actualOddRelativeGauge_stabilizes31 P hf h hU hV x]

namespace LinearRoof

variable {J : Type*} [Fintype J] [DecidableEq J]
variable (R : Palette k J) (N : Graph.Network P) (Y : Graph.Network R)
variable {F : List (E P) → Letters k (E R)}
variable (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
variable (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)

theorem actualSelectedOddRelativeDeviationCommutes31 :
    let L := a.odd.toStrict
    let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
    let hG : GaugeData P G := (adjustment P R N Y a strict).1
    Commute ((actualOddRelativeGauge31 P G hG).toLinearMap - 1)
      (insertionBar (gr P) (operations P N true)) := by
  exact actualOddRelativeGaugeDeviationCommutes31 P (adjustment P R N Y a strict).1
    (adjustment P R N Y a strict).2 (network_fixed P N).1
    (transfer_fixed a.odd.toStrict P R Y)

#print axioms actualSelectedOddRelativeDeviationCommutes31
end LinearRoof

#print axioms actualOddRelativeGauge_stabilizes31
#print axioms actualOddRelativeGaugeDeviationCommutes31
end HigherReconstruction.OddRoof.Taylor.Prism
end
