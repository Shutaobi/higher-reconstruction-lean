import HigherReconstruction.ContactBarBasisCoordinate
import HigherReconstruction.HHBarMonoBasis

/-! Specialize the coordinate pairing to the actual exterior-Laurent
basis used by the even graded Hochschild array, including colors
whose shifted basis exponent is nonzero. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar

open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial

variable {k I C : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] (P : Palette k I)

theorem actual_laurent_test {n : ℕ} (index : C ↪ P.S × ℤ)
    (off : ∀ c, index c ≠ (P.u,0)) (word labels : Fin n → C) :
    ∃ eval : Word k (Exterior k I) n →ₗ[k] k,
      eval (divided word (fun c => P.even (index c))) = 1 ∧
      ((∀ σ : Equiv.Perm (Fin n), word ≠ labels ∘ σ) →
        eval (divided labels (fun c => P.even (index c))) = 0) := by
  classical
  have unit : P.basic (P.u,0) = 1 := P.evenFrame.one
  let eval := coordinate (fun c => readBasis P.basic (P.u,0) (index c) unit (off c)) word
  refine ⟨eval, ?_, ?_⟩
  · simpa only [eval, P.basic_eq] using actual_basis_self P.basic (P.u,0) unit index off word
  · intro h
    simpa only [eval, P.basic_eq] using actual_basis_other P.basic (P.u,0) unit index off word labels h

#print axioms actual_laurent_test
end HigherReconstruction.ContactFormal.NormalizedBar
