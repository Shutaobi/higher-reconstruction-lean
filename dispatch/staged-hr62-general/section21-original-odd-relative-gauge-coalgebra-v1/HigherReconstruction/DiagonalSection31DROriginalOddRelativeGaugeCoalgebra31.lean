import HigherReconstruction.DiagonalSection31DROriginalOddRelativeGauge31
import HigherReconstruction.BarMarked

/-! Native deconcatenation for the actual relative gauge, not just its
linear inverse or compatibility with the two bar differentials. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarMarked
open scoped TensorProduct

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I) (f : Arrays P) (hf : GaugeData P f)

theorem actualOddExpandedGaugeInv_coalgebra31 :
    Coal (actualOddExpandedGaugeIso31 P f hf).symm.toLinearMap := by
  unfold Coal
  apply LinearMap.ext
  intro y
  let g := actualOddExpandedGaugeIso31 P f hf
  let T := TensorProduct.congr g g
  have hc : Coal g.toLinearMap := expand_is_coalgebra f
  have h := hc.apply (g.symm y)
  change deconcat (g (g.symm y)) = T (deconcat (g.symm y)) at h
  rw [g.apply_symm_apply] at h
  change deconcat (g.symm y) = T.symm (deconcat y)
  exact (T.symm_apply_apply _).symm.trans (congrArg T.symm h.symm)

theorem actualOddRelativeGauge_coalgebra31 :
    Coal (actualOddRelativeGauge31 P f hf).toLinearMap := by
  let s := (actualOddPeriodFlip31 P).toLinearMap
  let g := actualOddExpandedGaugeIso31 P f hf
  have hs : Coal s := parity_coal (chargeQ : E P → ℤ)
  have hg : Coal g.toLinearMap := expand_is_coalgebra f
  have hi : Coal g.symm.toLinearMap := actualOddExpandedGaugeInv_coalgebra31 P f hf
  change Coal (((g.symm.toLinearMap.comp s).comp g.toLinearMap).comp s)
  exact Coal.comp hs (Coal.comp hg (Coal.comp hs hi))

#print axioms actualOddExpandedGaugeInv_coalgebra31
#print axioms actualOddRelativeGauge_coalgebra31
end HigherReconstruction.OddRoof.Taylor.Prism
end
