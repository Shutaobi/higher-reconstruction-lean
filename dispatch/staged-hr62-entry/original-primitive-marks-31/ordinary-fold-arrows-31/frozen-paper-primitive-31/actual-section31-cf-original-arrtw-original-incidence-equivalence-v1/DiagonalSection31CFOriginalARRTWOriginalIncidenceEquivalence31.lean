import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalParentConjugate31
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-! Actual original finite tree incidence, once per nonroot node.
The dependent sum enumerates `(parent,B), child` on the literal
nested family and includes the genuine singleton leaves. Unique
parent is the verified canonical one. This is the exact finite
reindex underlying the weighted Slot dimension; it does not
assume equality of chart coordinate cardinalities. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

abbrev CF31ARRTWOriginalNonRoot31 (F : Finset (Finset (CFDoubleLabels31 b n))) :=
  {S : Finset (CFDoubleLabels31 b n) // S ∈ F ∧ S ≠ Finset.univ}

abbrev CF31ARRTWOriginalIncidence31 (F : Finset (Finset (CFDoubleLabels31 b n))) :=
  Σ P : {P : Finset (CFDoubleLabels31 b n) // P ∈ F},
    ↥(cf31ARRTWOriginalChildren31 F P.val)

def cf31ARRTWOriginalIncidenceChild31 (F : Finset (Finset (CFDoubleLabels31 b n)))
    (e : CF31ARRTWOriginalIncidence31 F) : CF31ARRTWOriginalNonRoot31 F :=
  let h := cf31ARRTWOriginalChildren_proper31 F e.1.val e.2.val e.2.property
  ⟨e.2.val,h.1,fun eq => h.2.2 (eq.symm ▸ Finset.subset_univ e.1.val)⟩

def cf31ARRTWOriginalIncidenceEquiv31
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (root : (Finset.univ : Finset (CFDoubleLabels31 b n)) ∈ F)
    (nonempty : ∀ S ∈ F, Finset.Nonempty S)
    (laminar : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    CF31ARRTWOriginalIncidence31 F ≃ CF31ARRTWOriginalNonRoot31 F := by
  classical
  apply Equiv.ofBijective (cf31ARRTWOriginalIncidenceChild31 F)
  constructor
  · rintro ⟨P,S⟩ ⟨Q,T⟩ e
    have h : S.val = T.val := congrArg Subtype.val e
    let R := cf31ARRTWOriginalIncidenceChild31 F ⟨P,S⟩
    obtain ⟨U,_,u⟩ := cf31ARRTWOriginalParent_existsUnique31 F root laminar S.val
      R.property.1 (nonempty S.val R.property.1) R.property.2
    have p : P.val = U := u _ ⟨P.property,S.property⟩
    have q : Q.val = U := u _ ⟨Q.property,h.symm ▸ T.property⟩
    have eq : Q = P := Subtype.ext (q.trans p.symm)
    subst Q
    exact congrArg (Sigma.mk P) (Subtype.ext h)
  · intro S
    obtain ⟨P,hP,_⟩ := cf31ARRTWOriginalParent_existsUnique31 F root laminar S.val
      S.property.1 (nonempty S.val S.property.1) S.property.2
    exact ⟨⟨⟨P,hP.1⟩,⟨S.val,hP.2⟩⟩,Subtype.ext rfl⟩

theorem cf31ARRTWOriginalIncidence_sum31 {M : Type*} [AddCommMonoid M]
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (root : (Finset.univ : Finset (CFDoubleLabels31 b n)) ∈ F)
    (nonempty : ∀ S ∈ F, Finset.Nonempty S)
    (laminar : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (f : CF31ARRTWOriginalNonRoot31 F → M) :
    (∑ P : {P : Finset (CFDoubleLabels31 b n) // P ∈ F},
      ∑ S : ↥(cf31ARRTWOriginalChildren31 F P.val), f (cf31ARRTWOriginalIncidenceChild31 F ⟨P,S⟩)) =
      ∑ S : CF31ARRTWOriginalNonRoot31 F, f S := by
  classical
  calc
    _ = ∑ E : CF31ARRTWOriginalIncidence31 F, f (cf31ARRTWOriginalIncidenceChild31 F E) :=
      (Fintype.sum_sigma _).symm
    _ = _ := Equiv.sum_comp (cf31ARRTWOriginalIncidenceEquiv31 F root nonempty laminar) f

#print axioms cf31ARRTWOriginalIncidenceEquiv31
#print axioms cf31ARRTWOriginalIncidence_sum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
