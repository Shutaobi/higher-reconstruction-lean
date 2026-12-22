import HigherReconstruction.PeifferJetMaps

/-! # Effective limit of compatible weighted transformations
Extract the units as images of 1, then divide. Both towers are
compatible, with the original action applied BEFORE normalization. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

open ContactFormal.Adic
variable (I : Ideal A) [I.IsPrime] {m n r : ℕ}

theorem restrict_self (n : ℕ) (g : group k (Quot I n)) : restrict I (le_refl n) g = g := by
  apply group_ext
  intro x
  have id (y : Quot I n) : drop (k:=k) I (le_refl n) y = y := by
    obtain ⟨y,rfl⟩ := cut_surjective (k:=k) I y
    rw [drop_cut]
  exact (congrArg (restrict I (le_refl n) g).val (id x).symm).trans
    ((restrict_apply _ _ _ _).trans (id _))

variable (F G : A) (p : ∀ n, Transport k I F G n)
  (co : ∀ n, lower I F G (n+1) n (Nat.le_succ n) (p (n+1)) = p n)

include co in
theorem all_levels (m n : ℕ) (h : m ≤ n) :
    restrict I h (p n).val = (p m).val := by
  induction n,h using Nat.le_induction with
  | base => exact restrict_self I _ _
  | succ n h ih =>
    have a : restrict I (Nat.le_succ n) (p (n+1)).val = (p n).val :=
      congrArg Subtype.val (co n)
    rw [← restrict_comp I h (Nat.le_succ n),a,ih]

include co in
theorem from_levels [IsAdicComplete I A] :
    ∃ (σ : A ≃ₐ[k] A) (u : Aˣ), σ F = u.val * G := by
  have h := all_levels I F G p co
  let T : Tower (k:=k) I := {
    levels := fun n => Element.normalize (p n).val
    natural := by
      intro m n e x
      rw [← h m n e]
      exact Element.descend_normalize _ (drop_surjective I e) (p n).val
        ⟨preserves_weight I e _,preserves_weight I e _⟩ x }
  let u := fun n => Element.weight (p n).val
  have c : CoherentUnits (k:=k) u := by
    intro m n e
    unfold u
    rw [← h m n e]
    exact Element.descend_weight _ (drop_surjective I e) (p n).val
      ⟨preserves_weight I e _,preserves_weight I e _⟩
  have eq : T.assemble F * (liftUnits u c).val = G :=
    compatible_contact T u c F G (fun n =>
      (Element.action (p n).val _).trans (p n).property)
  refine ⟨T.assemble,(liftUnits u c)⁻¹,?_⟩
  rw [← eq,mul_comm (T.assemble F),← mul_assoc,Units.inv_mul,one_mul]

#print axioms from_levels
end HigherReconstruction.ContactDescent

