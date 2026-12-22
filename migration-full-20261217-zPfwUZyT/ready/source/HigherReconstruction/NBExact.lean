import HigherReconstruction.NBSupport
import HigherReconstruction.PeifferAddGenerator

/-!
# Localization of a short exact sequence of actual modules
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open scoped Classical
universe u

variable {T X Y Z : Type u} [CommRing T] [AddCommGroup X] [Module T X]
  [AddCommGroup Y] [Module T Y] [AddCommGroup Z] [Module T Z] (S : Submonoid T)

theorem exact_at (i : X →ₗ[T] Y) (p : Y →ₗ[T] Z)
    (e : ∀ y, p y = 0 ↔ ∃ x, i x = y) :
    ∀ y, LocalizedModule.map S p y = 0 ↔ ∃ x, LocalizedModule.map S i x = y := by
  intro y
  constructor
  · induction y using LocalizedModule.induction_on with
    | _ y s =>
      intro h
      rw [LocalizedModule.map_mk,←LocalizedModule.zero_mk (1:S),LocalizedModule.mk_eq] at h
      obtain ⟨t,ht⟩ := h
      rw [one_smul,smul_zero,smul_zero] at ht
      have hz : p (t • y) = 0 := by
        change p ((t:T) • y) = _
        rw [map_smul]
        exact ht
      obtain ⟨x,hx⟩ := (e _).mp hz
      exact ⟨LocalizedModule.mk x (t*s), by rw [LocalizedModule.map_mk,hx,
        LocalizedModule.mk_cancel_common_left]⟩
  · rintro ⟨x,rfl⟩
    induction x using LocalizedModule.induction_on with
    | _ x s =>
      rw [LocalizedModule.map_mk,LocalizedModule.map_mk,(e _).mpr ⟨x,rfl⟩,LocalizedModule.zero_mk]

#print axioms exact_at
end HigherReconstruction.FiniteQuotient.Recognition
