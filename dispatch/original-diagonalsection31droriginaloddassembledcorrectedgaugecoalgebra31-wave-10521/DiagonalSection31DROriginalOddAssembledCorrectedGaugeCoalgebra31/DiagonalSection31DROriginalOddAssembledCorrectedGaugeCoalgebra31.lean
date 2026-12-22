import HigherReconstruction.DiagonalSection31DROriginalOddCorrectedGaugeCut31
import HigherReconstruction.DiagonalSection31DROriginalOddCorrectedGaugeTensorCut31

/-! The assembled corrected operator for the originally selected arrow
preserves deconcatenation and the Laurent period sign.  For each x we
compare the actual finite map at one cut for x and for deconcat x;
the finite cut is not chosen uniformly over the bar space. -/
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
open scoped TensorProduct

variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  [Fintype J] [DecidableEq J]
variable (P : Palette k I) (R : Palette k J) (N : Graph.Network P) (Y : Graph.Network R)
variable {F : List (E P) → Letters k (E R)}
variable (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
variable (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)

theorem actualSelectedOddAssembledCorrectedGauge_coalgebra31 :
    let L := a.odd.toStrict
    let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
    let hG : GaugeData P G := (adjustment P R N Y a strict).1
    Coal (actualOddCorrectedGauge31 P G hG) := by
  let L := a.odd.toStrict
  let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
  let hG : GaugeData P G := (adjustment P R N Y a strict).1
  let Γ := actualOddCorrectedGauge31 P G hG
  let D : Module.End k (W P) := (actualOddRelativeGauge31 P G hG).toLinearMap - 1
  let Δ : W P →ₗ[k] W P ⊗[k] W P := deconcat
  change Coal Γ
  unfold Coal
  apply LinearMap.ext
  intro x
  change Δ (Γ x) = TensorProduct.map Γ Γ (Δ x)
  obtain ⟨q,hq⟩ := actualSelectedOddCorrectedGauge_cut31 P R N Y a strict x
  obtain ⟨b,hb⟩ := actualOddCorrectedGauge_tensorCommonCut31 P G hG (Δ x)
  let r := max (actualOddRelativePathBound31 P G hG x) (max q b)
  let T := (expand G).comp (pathAt D r (2:k)⁻¹)
  have hx : Γ x = T x := actualOddCorrectedGauge_at_cut31 P G hG x r (le_max_left _ _)
  have hcoal : Δ (T x) = TensorProduct.map T T (Δ x) :=
    (hq r ((le_max_left _ _).trans (le_max_right _ _))).2.1
  have hten : TensorProduct.map Γ Γ (Δ x) = TensorProduct.map T T (Δ x) :=
    hb r ((le_max_right _ _).trans (le_max_right _ _))
  exact (congrArg Δ hx).trans (hcoal.trans hten.symm)

theorem actualSelectedOddAssembledCorrectedGauge_sign31 (x : W P) :
    let L := a.odd.toStrict
    let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
    let hG : GaugeData P G := (adjustment P R N Y a strict).1
    let Γ := actualOddCorrectedGauge31 P G hG
    let s := actualOddPeriodFlip31 P
    s (Γ (s x)) = Γ x := by
  let L := a.odd.toStrict
  let G := Unary.Taylor.adjusted P.oddFrame R.oddFrame F L
  let hG : GaugeData P G := (adjustment P R N Y a strict).1
  let Γ := actualOddCorrectedGauge31 P G hG
  let D : Module.End k (W P) := (actualOddRelativeGauge31 P G hG).toLinearMap - 1
  let s := actualOddPeriodFlip31 P
  change s (Γ (s x)) = Γ x
  obtain ⟨q,hq⟩ := actualSelectedOddCorrectedGauge_cut31 P R N Y a strict x
  let r := max (actualOddRelativePathBound31 P G hG (s x)) (max (actualOddRelativePathBound31 P G hG x) q)
  let T := (expand G).comp (pathAt D r (2:k)⁻¹)
  have hsx : Γ (s x) = T (s x) :=
    actualOddCorrectedGauge_at_cut31 P G hG (s x) r (le_max_left _ _)
  have hx : Γ x = T x :=
    actualOddCorrectedGauge_at_cut31 P G hG x r ((le_max_left _ _).trans (le_max_right _ _))
  have hsign : s (T (s x)) = T x :=
    (hq r ((le_max_right _ _).trans (le_max_right _ _))).1
  exact (congrArg s hsx).trans (hsign.trans hx.symm)

#print axioms actualSelectedOddAssembledCorrectedGauge_coalgebra31
#print axioms actualSelectedOddAssembledCorrectedGauge_sign31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
end
