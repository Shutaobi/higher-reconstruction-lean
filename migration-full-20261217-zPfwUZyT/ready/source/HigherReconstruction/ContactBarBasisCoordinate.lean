import HigherReconstruction.ContactBarColorEvaluation

/-! The dual test acts on actual normalized tensors. A coordinate of
a true algebra basis descends to the quotient exactly away from the
unit coordinate. No linear functional is assumed on a formal cell. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar
open Finset

variable {k A T C : Type} [Field k] [CharZero k] [Ring A] [Algebra k A]
  [Fintype C] [DecidableEq C] [DecidableEq T]

def readBasis (B : Module.Basis T k A) (e t : T) (unit : B e = 1) (neq : t ≠ e) :
    Aug k A →ₗ[k] k :=
  (scalars k A).liftQ (B.coord t) (by
    rw [scalars, Submodule.span_le]
    intro x hx
    have E : x = 1 := Set.mem_singleton_iff.mp hx
    subst x
    change B.coord t 1 = 0
    rw [← unit, Module.Basis.coord_apply, B.repr_self, Finsupp.single_eq_of_ne neq])

omit [CharZero k] in
theorem readBasis_norm (B : Module.Basis T k A) (e t j : T) (unit : B e = 1) (neq : t ≠ e) :
    readBasis B e t unit neq (norm (B j)) = if t = j then 1 else 0 := by
  change B.coord t (B j) = _
  rw [Module.Basis.coord_apply, B.repr_self]
  by_cases h : t = j
  · subst j
    simp
  · rw [if_neg h,Finsupp.single_eq_of_ne h]

variable (B : Module.Basis T k A) (e : T) (unit : B e = 1)
  (index : C ↪ T) (off : ∀ c, index c ≠ e)

theorem actual_basis_self {n : ℕ} (word : Fin n → C) :
    coordinate (fun c => readBasis B e (index c) unit (off c)) word
      (divided word fun c => B (index c)) = 1 := by
  apply coordinate_divided_self
  intro c d
  simp only [readBasis_norm, index.injective.eq_iff]

omit [CharZero k] in
theorem actual_basis_other {n : ℕ} (word labels : Fin n → C)
    (not_perm : ∀ σ : Equiv.Perm (Fin n), word ≠ labels ∘ σ) :
    coordinate (fun c => readBasis B e (index c) unit (off c)) word
      (divided labels fun c => B (index c)) = 0 := by
  apply coordinate_divided_other _ _ _ _ ?_ not_perm
  intro c d
  simp only [readBasis_norm, index.injective.eq_iff]

#print axioms readBasis_norm
#print axioms actual_basis_self
#print axioms actual_basis_other
end HigherReconstruction.ContactFormal.NormalizedBar
