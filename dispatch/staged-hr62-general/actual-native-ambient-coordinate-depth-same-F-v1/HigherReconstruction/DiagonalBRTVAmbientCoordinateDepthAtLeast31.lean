import HigherReconstruction.FKVariable
import HigherReconstruction.FEMove
import HigherReconstruction.FormalDiagonalHessian

/-! Convert the actual coordinate parameters to the native module-depth
witness used for the same ambient equation. No extension theorem is used. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth
universe u
variable {S : Type u} [CommRing S]

private theorem list_mem_generatedIdeal31 (l : List S) {x : S}
    (hx : x ∈ l) : x ∈ ideal l := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    change x ∈ ideal l ⊔ Ideal.span ({a} : Set S)
    rcases List.mem_cons.mp hx with e | h
    · subst x
      have ha : a ∈ Ideal.span ({a} : Set S) := Ideal.subset_span (by simp)
      exact (le_sup_right : Ideal.span ({a} : Set S) ≤
        ideal l ⊔ Ideal.span ({a} : Set S)) ha
    · exact (le_sup_left : ideal l ≤ ideal l ⊔ Ideal.span ({a} : Set S)) (ih h)

theorem atLeastSelf_of_parameters31 [IsLocalRing S] {d : ℕ}
    (p : Parameters S d) : AtLeast S S d := by
  obtain ⟨l, hl, hgen, hw⟩ := p
  refine ⟨l, hl, ?_, ⟨hw, 1, ?_⟩⟩
  · intro x hx
    rw [← hgen]
    exact list_mem_generatedIdeal31 l hx
  · rw [Depth.scalar l, hgen]
    intro h1
    change ¬ IsUnit (1 : S) at h1
    exact h1 isUnit_one

#print axioms atLeastSelf_of_parameters31
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u v

theorem actualAmbientCoordinateDepthAtLeast31 (k : Type u) (I : Type v)
    [Field k] [Fintype I] : Depth.AtLeast (P k I) (P k I) (Fintype.card I) :=
  Depth.atLeastSelf_of_parameters31 (Series.ambient k I)

#print axioms actualAmbientCoordinateDepthAtLeast31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
