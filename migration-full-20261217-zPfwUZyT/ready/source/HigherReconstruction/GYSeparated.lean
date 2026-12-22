import HigherReconstruction.GYMinimal

/-!
# Separation, continuity and transport of completed quotient topologies
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

variable {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

def RadSep (A : Type u) [Ring A] : Prop :=
  ∀ x : A, (∀ n : ℕ, x ∈ (Ring.jacobson A)^n) → x=0

variable [Fintype J]

theorem sep_free : RadSep (Free k J) := by
  intro x hx
  exact Van.zero_of_all fun n => (power_iff _ _).mp (hx n)

theorem sep_jac {W : Series k J} (h : Normal (bouquet J) W) : RadSep (JacRing W) := by
  intro x hx
  obtain ⟨x,rfl⟩ := πFree_surjective W x
  apply (jac_ker _).mpr
  apply (jac_closed (order J) W).closed _ (asFormal x).property
  intro n
  obtain ⟨y,hy,he⟩ := (jac_power h _ _).mp (hx n)
  refine ⟨_,(jac_ker (x-y)).mp (by rw [map_sub,he,sub_self]),?_⟩
  intro w hw
  rw [weightLength]
  change c k w (x-y) = c k w x
  rw [map_sub,hy _ hw,sub_zero]

namespace MinPres
variable (p : MinPres k J A)

include p in
theorem equiv_iff (φ : A ≃ₐ[k] B) (x : A) (n : ℕ) :
    φ x ∈ (Ring.jacobson B)^n ↔ x ∈ (Ring.jacobson A)^n := by
  rw [(p.transport φ).powers,p.powers]
  change (∃ y, Van n y ∧ φ (p.ρ y) = φ x) ↔ _
  simp only [φ.injective.eq_iff]

include p in
theorem sep_transport (φ : A ≃ₐ[k] B) (h : RadSep A) : RadSep B := by
  intro x hx
  obtain ⟨x,rfl⟩ := φ.surjective x
  rw [h x (fun n => (p.equiv_iff φ x n).mp (hx n)),map_zero]

end MinPres

theorem jet_bicontinuous {W : Series k J} (h : Normal (bouquet J) W)
    {K : Type u} [Fintype K] {U : Series k K} (g : Normal (bouquet K) U)
    (φ : JacRing W ≃ₐ[k] JacRing U) (n : ℕ) (x : JacRing W) :
    (∃ z : Free k K, Van n z ∧ πFree U z = φ x) ↔
      (∃ y : Free k J, Van n y ∧ πFree W y = x) := by
  rw [←jac_power g,←jac_power h]
  exact (jacPres h).equiv_iff φ x n

#print axioms sep_jac
#print axioms MinPres.sep_transport
#print axioms jet_bicontinuous
end HigherReconstruction.PCDual.GZ.Jacobi
