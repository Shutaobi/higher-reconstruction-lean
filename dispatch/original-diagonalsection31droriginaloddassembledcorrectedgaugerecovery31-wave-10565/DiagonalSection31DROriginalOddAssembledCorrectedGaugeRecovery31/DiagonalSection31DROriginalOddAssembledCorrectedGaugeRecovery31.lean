import HigherReconstruction.DiagonalSection31DROriginalOddAssembledCorrectedGaugeCoalgebra31
import HigherReconstruction.DiagonalSection31DROriginalOddAssembledCorrectedGaugeUnit31

/-! Recover the actual corrected operator from its own Taylor read.
The difference from its expansion is a relative coderivation with
zero corestriction on the actual bar. Detection only requires both
maps to fix the empty word, not an external counital hypothesis. -/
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
open scoped TensorProduct

variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  [Fintype J] [DecidableEq J]
variable (P : Palette k I) (R : Palette k J) (N : Graph.Network P) (Y : Graph.Network R)
variable {F : List (E P) → Letters k (E R)}
variable (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
variable (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)

theorem actualSelectedOddAssembledCorrectedGauge_eq_expand_read31 :
    let L := a.odd.toStrict
    let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
    let hG : GaugeData P G := (adjustment P R N Y a strict).1
    let Γ := actualOddCorrectedGauge31 P G hG
    Γ = expand (Characteristic.read Γ) := by
  let L := a.odd.toStrict
  let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
  let hG : GaugeData P G := (adjustment P R N Y a strict).1
  let Γ := actualOddCorrectedGauge31 P G hG
  let c := Characteristic.read Γ
  let T : Module.End k (W P) := expand c
  let Δ : W P →ₗ[k] W P ⊗[k] W P := deconcat
  change Γ = T
  have hΓΔ : Δ.comp Γ = (TensorProduct.map Γ Γ).comp Δ :=
    actualSelectedOddAssembledCorrectedGauge_coalgebra31 P R N Y a strict
  have hTΔ : Δ.comp T = (TensorProduct.map T T).comp Δ := expand_is_coalgebra c
  have hΓ₀ : Γ (1 : W P) = 1 := by
    simpa only [word_nil] using (actualOddCorrectedGauge_wordNormalization31 P G hG).1
  have hT₀ : T (1 : W P) = 1 := expand_empty c
  have hΓcore : (corestrict (k:=k) (A:=E P)).comp Γ = taylor c := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,taylor_word]
    cases w with
    | nil => exact actualOddCorrectedGauge_read_empty31 P G hG
    | cons b w => rfl
  have hTcore : (corestrict (k:=k) (A:=E P)).comp T = taylor c := corestrict_expand c
  have hzero : (corestrict (k:=k) (A:=E P)).comp (Γ-T) = 0 := by
    rw [LinearMap.comp_sub,hΓcore,hTcore,sub_self]
  have htensor : TensorProduct.map (Γ-T) T + TensorProduct.map Γ (Γ-T) =
      TensorProduct.map Γ Γ - TensorProduct.map T T := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.add_apply,LinearMap.sub_apply,TensorProduct.map_tmul,
      TensorProduct.sub_tmul,TensorProduct.tmul_sub]
    abel
  have hrel : Relative T Γ (Γ-T) := by
    change Δ.comp (Γ-T) = (TensorProduct.map (Γ-T) T + TensorProduct.map Γ (Γ-T)).comp Δ
    rw [LinearMap.comp_sub,hΓΔ,hTΔ,htensor,LinearMap.sub_comp]
  exact sub_eq_zero.mp (hrel.detect hT₀ hΓ₀ hzero)

#print axioms actualSelectedOddAssembledCorrectedGauge_eq_expand_read31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
end
