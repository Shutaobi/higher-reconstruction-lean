import D5GeoKMNamedPrincipalLocalizationPushout
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A map that makes both marked slot products units makes the union
product a unit even when the two slot sets overlap. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalPrincipalUnionPushout
open scoped BigOperators
universe u v
variable {A : Type u} [CommRing A] {I : Type v} [DecidableEq I]
variable (f : I → A)

private theorem slot_of_unit_prod (J : Finset I) (j : I) (hj : j ∈ J)
    (h : IsUnit (∏ a ∈ J, f a)) : IsUnit (f j) := by
  obtain ⟨u, hu⟩ := h
  have hprod : f j * (∏ a ∈ J.erase j, f a) = (u : A) := by
    calc
      _ = ∏ a ∈ insert j (J.erase j), f a := (Finset.prod_insert (Finset.notMem_erase _ _)).symm
      _ = ∏ a ∈ J, f a := by rw [Finset.insert_erase hj]
      _ = _ := hu.symm
  refine ⟨⟨f j, (∏ a ∈ J.erase j, f a) * (↑(u⁻¹) : A), ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, hprod]
    exact u.val_inv
  · rw [mul_comm ((∏ a ∈ J.erase j, f a) * (↑(u⁻¹) : A)), ← mul_assoc, hprod]
    exact u.val_inv

private theorem unit_prod_of_slots (J : Finset I) : (∀ j ∈ J, IsUnit (f j)) → IsUnit (∏ j ∈ J, f j) := by
  induction J using Finset.induction_on with
  | empty => intro h; simp
  | insert j J hj ih =>
    intro h
    rw [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih (fun a ha => h a (Finset.mem_insert_of_mem ha)))

theorem isUnit_prod_union_of_two (J L : Finset I)
    (hJ : IsUnit (∏ j ∈ J, f j)) (hL : IsUnit (∏ j ∈ L, f j)) :
    IsUnit (∏ j ∈ J ∪ L, f j) := by
  apply unit_prod_of_slots f
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · exact slot_of_unit_prod f J j hj hJ
  · exact slot_of_unit_prod f L j hj hL

#print axioms isUnit_prod_union_of_two
end HigherReconstruction.D5Contact.HROriginalPrincipalUnionPushout
