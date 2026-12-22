import HigherReconstruction.DiagonalSection31DROriginalOddRelativePathLinear31
import HigherReconstruction.ContactBarTensor

/-! A finite tensor of original odd bar word sums has a joint cut for
both factors of the *assembled corrected gauge*. This is just a
tensor read, without any coalgebra hypothesis or global bound. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.BarLog
open scoped TensorProduct

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I) (f : Arrays P) (hf : GaugeData P f)

theorem actualOddCorrectedGauge_tensorCommonCut31 (y : W P ⊗[k] W P) :
    let Γ := actualOddCorrectedGauge31 P f hf
    let N : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
    ∃ q : ℕ, ∀ r ≥ q,
      let T := (expand f).comp (pathAt N r (2:k)⁻¹)
      TensorProduct.map Γ Γ y = TensorProduct.map T T y := by
  let Γ := actualOddCorrectedGauge31 P f hf
  let N : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
  let T (r : ℕ) : Module.End k (W P) := (expand f).comp (pathAt N r (2:k)⁻¹)
  change ∃ q : ℕ, ∀ r ≥ q, TensorProduct.map Γ Γ y = TensorProduct.map (T r) (T r) y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0,fun _ _ => by simp only [map_zero]⟩
  | tmul x y =>
    refine ⟨max (actualOddRelativePathBound31 P f hf x) (actualOddRelativePathBound31 P f hf y), ?_⟩
    intro r hr
    have ex : Γ x = T r x :=
      actualOddCorrectedGauge_at_cut31 P f hf x r ((le_max_left _ _).trans hr)
    have ey : Γ y = T r y :=
      actualOddCorrectedGauge_at_cut31 P f hf y r ((le_max_right _ _).trans hr)
    simp only [TensorProduct.map_tmul,ex,ey]
  | add x y ihx ihy =>
    obtain ⟨a,ha⟩ := ihx
    obtain ⟨b,hb⟩ := ihy
    refine ⟨max a b, ?_⟩
    intro r hr
    rw [map_add,map_add,ha r ((le_max_left _ _).trans hr),hb r ((le_max_right _ _).trans hr)]

#print axioms actualOddCorrectedGauge_tensorCommonCut31
end HigherReconstruction.OddRoof.Taylor.Prism
end
