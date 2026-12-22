import HigherReconstruction.D5GeoPush
import HigherReconstruction.D5GeoVertexChange
import HigherReconstruction.PeifferStableMap

/-!
# The finite diagram algebra as actual stable endomorphisms

No choice of an abstract equivalence of algebras is needed. The map
sends the class of an endomorphism of M to the deletion quotient of
the section corresponding to its zero extension to R_c ⊕ M.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry


namespace Delete
open BalancedModel FiniteQuotient Standard
universe u
variable (k : Type u) [Field k] {R M A : Type u} [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [Ring A] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
  {Γ : Type*} [Ring Γ] [Algebra R Γ]
  (f : Γ ≃ₐ[R] Module.End R (R × M)) (q : Γ →ₐ[R] A)

def fromEnd : Module.End R (R × M) →ₐ[k] A :=
  (q.comp f.symm.toAlgHom).restrictScalars k

theorem fromEnd_apply (x : Γ) : fromEnd k f q (f x) = q x := by
  change q (f.symm (f x)) = _
  rw [AlgEquiv.symm_apply_apply]

variable {e : Γ} (h : QuotientBy q e) (he : f e = (C R M).e)

include h he in
theorem end_laws : QuotientBy (fromEnd k f q) (C R M).e :=
  transport h f.toRingEquiv _ _ he (fromEnd_apply k f q)

def comparison (h : QuotientBy q e) (he : f e = (C R M).e) : Stable R M ≃ₐ[k] A :=
  iso (fromEnd k f q) (end_laws k f q h he)

theorem comparison_mk (z : Module.End R M) :
    comparison k f q h he (Ideal.Quotient.mk (freeIdeal R M) z) =
      q (f.symm (push z)) := rfl

theorem comparison_inv (x : Γ) :
    (comparison k f q h he).symm (q x) = Ideal.Quotient.mk (freeIdeal R M) (clip (f x)) := by
  rw [← fromEnd_apply k f q x]
  exact iso_inv _ _ _

include k h he in
theorem kernel (z : Module.End R M) :
    q (f.symm (push z)) = 0 ↔ ViaFree z :=
  kernel_iff (fromEnd k f q) (end_laws k f q h he) z

end Delete

end HigherReconstruction.D5Contact.Formal.Geometry
