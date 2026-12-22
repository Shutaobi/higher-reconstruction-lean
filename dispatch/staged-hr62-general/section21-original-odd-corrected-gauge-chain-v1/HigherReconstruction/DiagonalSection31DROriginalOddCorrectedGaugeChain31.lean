import HigherReconstruction.DiagonalSection31DROriginalOddRelativePathLinear31
import HigherReconstruction.DiagonalSection31DROriginalOddRelativeStabilizer31
import HigherReconstruction.DiagonalSection31DROriginalOddBarHalfPrefix31

/-! The one assembled corrected gauge intertwines the two original odd
bar differentials. The finite equality is read at a common cut for x
and the original source differential of x, not a uniform cutoff. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.BarLog

variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  [Fintype J] [DecidableEq J]
variable (P : Palette k I) (R : Palette k J) (N : Graph.Network P) (Y : Graph.Network R)
variable {F : List (E P) → Letters k (E R)}
variable (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
variable (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)

theorem actualSelectedOddCorrectedGauge_chain31 :
    let L := a.odd.toStrict
    let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
    let V := Unary.Taylor.transfer (Unary.Taylor.linear P.oddFrame R.oddFrame L) (operations R Y true)
    let hG : GaugeData P G := (adjustment P R N Y a strict).1
    let Γ := actualOddCorrectedGauge31 P G hG
    Γ.comp (insertionBar (gr P) (operations P N true)) = (insertionBar (gr P) V).comp Γ := by
  let L := a.odd.toStrict
  let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
  let V := Unary.Taylor.transfer (Unary.Taylor.linear P.oddFrame R.oddFrame L) (operations R Y true)
  let hG : GaugeData P G := (adjustment P R N Y a strict).1
  let Γ := actualOddCorrectedGauge31 P G hG
  let D : Module.End k (W P) := (actualOddRelativeGauge31 P G hG).toLinearMap - 1
  let BU := insertionBar (gr P) (operations P N true)
  let BV := insertionBar (gr P) V
  change Γ.comp BU = BV.comp Γ
  apply LinearMap.ext
  intro x
  change Γ (BU x) = BV (Γ x)
  let r := max (actualOddRelativePathBound31 P G hG (BU x)) (actualOddRelativePathBound31 P G hG x)
  let T := (expand G).comp (pathAt D r (2:k)⁻¹)
  have hT : T.comp BU = BV.comp T :=
    pathAt_preserves_odd_bar_endpoints31 P (adjustment P R N Y a strict).2 D
      (actualSelectedOddRelativeDeviationCommutes31 P R N Y a strict) r (2:k)⁻¹
  calc
    _ = T (BU x) := actualOddCorrectedGauge_at_cut31 P G hG (BU x) r (le_max_left _ _)
    _ = BV (T x) := LinearMap.congr_fun hT x
    _ = _ := congrArg BV (actualOddCorrectedGauge_at_cut31 P G hG x r (le_max_right _ _)).symm

#print axioms actualSelectedOddCorrectedGauge_chain31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
end
