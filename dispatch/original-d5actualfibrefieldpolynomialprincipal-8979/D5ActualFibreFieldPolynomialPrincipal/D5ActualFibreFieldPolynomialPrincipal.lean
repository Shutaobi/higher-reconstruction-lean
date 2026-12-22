import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PrincipalIdealDomain

/-! A field polynomial ideal is principal, using the physically
available monic division operation. This supplies the PID step on
actual residue polynomial rings without importing the unmounted
FieldDivision or a newer polynomial Krull dimension theorem. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open Polynomial
universe u

theorem actualFibreFieldPolynomial_idealPrincipal
    {F : Type u} [Field F] (I : Ideal (Polynomial F)) : I.IsPrincipal := by
  classical
  by_cases hi : I = ⊥
  · refine ⟨0, ?_⟩
    change I = Ideal.span ({(0 : Polynomial F)} : Set (Polynomial F))
    exact hi.trans Ideal.span_singleton_zero.symm
  have nonzero : ∃ x : Polynomial F, x ∈ I ∧ x ≠ 0 := by
    by_contra hn
    apply hi
    refine le_antisymm ?_ bot_le
    intro x hx
    apply Ideal.mem_bot.mpr
    by_contra hne
    exact hn ⟨x,hx,hne⟩
  let occurs (n : ℕ) : Prop := ∃ x : Polynomial F, x ∈ I ∧ x ≠ 0 ∧ x.natDegree = n
  have existsDegree : ∃ n, occurs n := by
    obtain ⟨x,hx,hne⟩ := nonzero
    exact ⟨x.natDegree,x,hx,hne,rfl⟩
  obtain ⟨f,hf,hf0,hd⟩ := Nat.find_spec existsDegree
  have lc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have unit : IsUnit f.leadingCoeff⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero lc)
  let m := C (f.leadingCoeff⁻¹) * f
  have hm : m.Monic := by
    change (C (f.leadingCoeff⁻¹) * f).leadingCoeff = 1
    rw [leadingCoeff_C_mul_of_isUnit unit f, inv_mul_cancel₀ lc]
  have hmI : m ∈ I := I.mul_mem_left _ hf
  have hmdeg : m.natDegree = Nat.find existsDegree :=
    (natDegree_C_mul_of_isUnit unit f).trans hd
  refine ⟨m, le_antisymm ?_ ?_⟩
  · intro g hg
    have remI : g %ₘ m ∈ I := by
      rw [modByMonic_eq_sub_mul_div g hm]
      exact I.sub_mem hg (I.mul_mem_right _ hmI)
    have remZero : g %ₘ m = 0 := by
      by_contra hn
      have min : Nat.find existsDegree ≤ (g %ₘ m).natDegree :=
        Nat.find_min' existsDegree ⟨g %ₘ m,remI,hn,rfl⟩
      have less : (g %ₘ m).natDegree < m.natDegree :=
        natDegree_lt_natDegree hn (degree_modByMonic_lt g hm)
      exact (not_lt_of_ge min) (less.trans_eq hmdeg)
    exact Ideal.mem_span_singleton.mpr ⟨g /ₘ m, by
      calc
        g = g %ₘ m + m * (g /ₘ m) := (modByMonic_add_div g hm).symm
        _ = _ := by rw [remZero, zero_add]⟩
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmI)

theorem actualFibreFieldPolynomial_isPrincipalIdealRing
    (F : Type u) [Field F] : IsPrincipalIdealRing (Polynomial F) where
  principal := actualFibreFieldPolynomial_idealPrincipal

#print axioms actualFibreFieldPolynomial_idealPrincipal
#print axioms actualFibreFieldPolynomial_isPrincipalIdealRing
end HigherReconstruction.D5Contact.Formal.Geometry.Height
end
