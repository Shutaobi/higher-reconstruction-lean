import HigherReconstruction.DiagonalSection31DROriginalOddCorrectedGaugeFixedLog31
import HigherReconstruction.DiagonalSection31DROriginalOddAssembledCorrectedGaugeRecovery31
import HigherReconstruction.DiagonalSection31DROriginalOddCorrectedGaugeGrade31
import HigherReconstruction.DiagonalSection31DROriginalOddCorrectedGaugeChain31
import HigherReconstruction.OddRoofAnyGauge
import HigherReconstruction.OddRoofDiagram

/-! The corrected actual selected gauge gives a fixed edge at the
original M, then a literal even edge. The target is the original
unary transfer; no abstract component reflection is a premise. -/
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
open Gauge

variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  [Fintype J] [DecidableEq J]
variable (P : Palette k I) (R : Palette k J) (N : Graph.Network P) (Y : Graph.Network R)
variable {F : List (E P) → Letters k (E R)} {M : ℤ}
variable (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
variable (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)

include strict in
theorem actualSelectedOddCorrectedGauge_fixed_even_edge31
    (large : 3*((Fintype.card I:ℤ)+1) < M) (sq : ParitySquare P N) :
    let L := a.odd.toStrict
    Edge P .fixed M (oddPoint P N)
      (Unary.Taylor.transfer (up L P R) (oddPoint R Y)) ∧
    Edge P .even M (evenPoint P N)
      (Unary.Taylor.transfer (down L P R) (evenPoint R Y)) := by
  let L := a.odd.toStrict
  let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
  let hG : GaugeData P G := (adjustment P R N Y a strict).1
  let Γ := actualOddCorrectedGauge31 P G hG
  let c := Characteristic.read Γ
  let D : Module.End k (W P) := Γ-1
  let U : Arrays P := operations P N true
  let V : Arrays P := upOps L P R Y
  have hΓ : Γ = expand c := actualSelectedOddAssembledCorrectedGauge_eq_expand_read31 P R N Y a strict
  have hc : GaugeData P c :=
    ⟨actualOddCorrectedGauge_read_graded31 P G hG,
      actualOddCorrectedGauge_read_strict31 P G hG,
      actualOddCorrectedGauge_read_tangent31 P G hG⟩
  let X := gaugeLog P c hc
  have hD : deviation c = D := congrArg (fun E' : Module.End k (W P) => E'-1) hΓ.symm
  have hlog (E' : Module.End k (W P)) (nil' : LocallyNilpotent E') (e : E' = D) :
      Fixed (Characteristic.read (logarithm E' nil')) := by
    subst E'
    exact actualSelectedOddCorrectedGauge_log_read_fixed31 P R N Y a strict
  have hX : Fixed X := hlog (deviation c) (nilpotence P hc) hD
  have hOdd : X ∈ Pos P .odd M 0 := log_positive P hc large
  have hFixed : X ∈ Pos P .fixed M 0 := ⟨⟨hOdd.1,mem_fixed.mpr hX⟩,hOdd.2⟩
  have witness : AnyOrbit.LogWitness P .fixed M c X :=
    ⟨nilpotence P hc,log_pack P hc,hFixed⟩
  have hcmp : AnyOrbit.Compares P .fixed c U V := by
    change (expand c).comp (insertionBar (gr P) U) = (insertionBar (gr P) V).comp (expand c)
    rw [← hΓ]
    exact actualSelectedOddCorrectedGauge_chain31 P R N Y a strict
  have hmu : (raw P .fixed).m = mu₁ P := by
    change (d P).m = mu₁ P
    rw [d,dg₁_m]
  have src : MC P .fixed M (U-(raw P .fixed).m) := by
    rw [hmu]
    exact (diagram P N large sq).1
  obtain ⟨tgt,itv⟩ := AnyOrbit.gauge_edge P witness (uncurved_graph P N true)
    (transfer_uncurved L P R Y) hcmp src
  have e : Edge P .fixed M (U-(raw P .fixed).m) (V-(raw P .fixed).m) :=
    ⟨src,tgt,_,_,itv⟩
  have actual : Edge P .fixed M (oddPoint P N)
      (Unary.Taylor.transfer (up L P R) (oddPoint R Y)) := by
    rw [transfer_odd_point,oddPoint,← hmu]
    exact e
  have even := map_edge P (literal_DR P M) actual
  rw [endpoint_restrict P N,transfer_points L P R Y] at even
  exact ⟨actual,even⟩

#print axioms actualSelectedOddCorrectedGauge_fixed_even_edge31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
end
