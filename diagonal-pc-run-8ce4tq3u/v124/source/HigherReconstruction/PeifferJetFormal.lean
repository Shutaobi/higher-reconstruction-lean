import Mathlib.RingTheory.MvPowerSeries.Inverse
import HigherReconstruction.PeifferJetBasis
import HigherReconstruction.PeifferJetMaps

/-! # Every formal contact restricts to the actual finite groups -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200


def combine (e : A ≃ₐ[k] A) (u : Aˣ) : group k A := by
  refine ⟨e.toLinearEquiv.trans
    ((LinearEquiv.smulOfUnit (R:=A) (M:=A) u).restrictScalars k),?_,?_⟩
  · intro x y
    change u.val * e (x*y) * (u.val * e 1) = u.val * e x * (u.val * e y)
    rw [map_mul,map_one,mul_one,mul_mul_mul_comm (u.val) (e x),mul_right_comm]
  · intro x y
    change e.symm ((u⁻¹).val * (x*y)) * e.symm ((u⁻¹).val * 1) =
      e.symm ((u⁻¹).val * x) * e.symm ((u⁻¹).val * y)
    rw [← map_mul,← map_mul (e.symm) ((u⁻¹).val*x),mul_one,
      mul_mul_mul_comm (u⁻¹).val x,mul_right_comm]

open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
namespace Disk
variable {J : Type v} [Fintype J] [DecidableEq J]
  {n : ℕ}
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000


theorem ideal_test (f : MvPowerSeries J k) : f ∈ coordIdeal k J ↔ ¬ IsUnit f := by
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]
  exact ⟨coordIdeal_const_zero,fun h => by
    simpa only [pow_one] using order_coordIdeal (n:=1) (f:=f)
      (by simpa using order_one_le_of_const_zero f h)⟩

theorem coordinate_power (e : MvPowerSeries J k ≃ₐ[k] MvPowerSeries J k)
    {x : MvPowerSeries J k} (h : x ∈ coordIdeal k J ^ n) : e x ∈ coordIdeal k J ^ n := by
  have l : (coordIdeal k J).map e.toAlgHom ≤ (coordIdeal k J).map (AlgHom.id k _) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    apply Ideal.mem_map_of_mem (AlgHom.id k _) (x:=e a)
    rw [ideal_test] at *
    intro he
    exact ha (by simpa using he.map e.symm)
  have g := power_map _ _ _ l n (Ideal.mem_map_of_mem e.toAlgHom h)
  obtain ⟨y,hy,eq⟩ := (Ideal.mem_map_iff_of_surjective (AlgHom.id k _)
    Function.surjective_id).mp g
  exact (show y = e x from eq) ▸ hy

theorem preserves_cut (g : group k (MvPowerSeries J k)) :
    Element.Preserves (cut (k:=k) (coordIdeal k J) n) g := by
  intro x hx
  rw [cut_zero] at hx ⊢
  rw [← Element.action g]
  exact Ideal.mul_mem_right _ _ (coordinate_power _ hx)

theorem transport_at (F G : MvPowerSeries J k)
    (e : MvPowerSeries J k ≃ₐ[k] MvPowerSeries J k) (u : (MvPowerSeries J k)ˣ)
    (h : e F = u.val * G) (n : ℕ) : Nonempty (Transport k (coordIdeal k J) F G n) := by
  let g := combine e u⁻¹
  have eq : g.val F = G := by
    change (u⁻¹).val * e F = G
    rw [h,← mul_assoc,Units.inv_mul,one_mul]
  refine ⟨⟨Element.descend (cut (k:=k) (coordIdeal k J) n)
    (cut_surjective _) g ⟨preserves_cut _,preserves_cut _⟩,?_⟩⟩
  exact (Element.descend_apply _ _ _ ⟨preserves_cut _,preserves_cut _⟩ F).trans
    (congrArg (cut (k:=k) _ _) eq)

#print axioms transport_at
end Disk
end HigherReconstruction.ContactDescent

