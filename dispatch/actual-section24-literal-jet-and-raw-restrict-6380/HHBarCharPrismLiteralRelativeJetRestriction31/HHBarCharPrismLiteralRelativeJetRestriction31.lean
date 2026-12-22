import HigherReconstruction.HHBarCharPrismMonoResidual31
import HigherReconstruction.HHBarCharPrismLiteralRelativeJetTensor

/-! Literal finite jets of the same signed residual. This is the exact
monochromatic word readback of restriction and differential in
the scalar tensor. It does not identify a derived relative HH complex. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped BigOperators

variable {k A : Type*} [Field k] {g : A → ℤ} {D : RawDG k g}

theorem literalRelativeJet_mono_residual_restrict31 (N : ℕ) (W : Odd D) (p : ℤ)
    (F : ℕ → Family k A) (i : Bool) (w : Path k A) (hw : Mono i w) :
    relativeJetPolynomialReduce k N (L k A)
      (∑ r ∈ Finset.range N,
        PolynomialModule.single k r (relativePrismPairResidual31 W p F i w r)) =
      relativeJetPolynomialReduce k N (L k A)
        (∑ r ∈ Finset.range N,
          PolynomialModule.single k r
            (Ordered.defect D p (Splice.restrict (F r) i) (tensor w))) := by
  apply congrArg (relativeJetPolynomialReduce k N (L k A))
  exact Finset.sum_congr rfl fun r _ =>
    congrArg (PolynomialModule.single k r) (relativePrismPairResidual_mono31 W p F i w r hw)

#print axioms literalRelativeJet_mono_residual_restrict31
end HigherReconstruction.Characteristic.DiagonalBar.Prism
