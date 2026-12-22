import HigherReconstruction.D5GeoCechRestrictions

/-! The ordered signed Čech tensor comparison uses only genuine
nonempty faces. There is no need to choose a tensor comparison for
the empty intersection of an open cover. The old signs and differential
are unchanged. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators TensorProduct
open TensorProduct
universe u
variable {B : Type u} [CommRing B] {m : ℕ}
variable {E F : Finset (Fin m) → Type u}
variable [∀ s, AddCommGroup (E s)] [∀ s, Module B (E s)]
variable [∀ s, AddCommGroup (F s)] [∀ s, Module B (F s)]
variable (A : Type u) [AddCommGroup A] [Module B A]

theorem orderedCechIntersection_nonempty {n : ℕ} (s : Intersection m n) : s.val.Nonempty :=
  Finset.card_pos.mp (by rw [s.property]; exact Nat.zero_lt_succ n)

def actualNonemptyBaseSlotsEquiv
    (β : ∀ (s : Finset (Fin m)), s.Nonempty → (A ⊗[B] E s) ≃ₗ[B] F s) (n : ℕ) :
    (A ⊗[B] Slots E n) ≃ₗ[B] Slots F n :=
  (TensorProduct.piRight B B A (fun s : Intersection m n => E s.val)).trans
    (LinearEquiv.piCongrRight fun s : Intersection m n => β s.val (orderedCechIntersection_nonempty s))

theorem actualNonemptyBaseSlotsEquiv_tmul
    (β : ∀ (s : Finset (Fin m)), s.Nonempty → (A ⊗[B] E s) ≃ₗ[B] F s) (n : ℕ)
    (a : A) (x : Slots E n) (s : Intersection m n) :
    actualNonemptyBaseSlotsEquiv A β n (a ⊗ₜ[B] x) s =
      β s.val (orderedCechIntersection_nonempty s) (a ⊗ₜ[B] x s) := rfl

theorem actualNonemptyCech_delta_base
    (β : ∀ (s : Finset (Fin m)), s.Nonempty → (A ⊗[B] E s) ≃ₗ[B] F s)
    (r : Restrictions (B:=B) E) (r' : Restrictions (B:=B) F)
    (h : ∀ (s : Finset (Fin m)) (i : Face s) (hs : (s.erase i.val).Nonempty) (a : A) (x : E (s.erase i.val)),
      β s (hs.mono (Finset.erase_subset i.val s)) (a ⊗ₜ[B] r s i x) =
        r' s i (β (s.erase i.val) hs (a ⊗ₜ[B] x))) (n : ℕ) :
    (actualNonemptyBaseSlotsEquiv A β (n+1)).toLinearMap.comp ((delta r n).lTensor A) =
      (delta r' n).comp (actualNonemptyBaseSlotsEquiv A β n).toLinearMap := by
  apply TensorProduct.ext'
  intro a x
  ext s
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    actualNonemptyBaseSlotsEquiv_tmul, delta_apply]
  rw [TensorProduct.tmul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have z := map_zsmul (TensorProduct.mk B A (E s.val) a) (sign s.val i.val) (r s.val i (x (face s i)))
  change a ⊗ₜ[B] (_ • _) = _ • (a ⊗ₜ[B] _) at z
  rw [z, map_zsmul]
  exact congrArg (fun u : F s.val => sign s.val i.val • u)
    (h s.val i (orderedCechIntersection_nonempty (face s i)) a (x (face s i)))

#print axioms orderedCechIntersection_nonempty
#print axioms actualNonemptyBaseSlotsEquiv_tmul
#print axioms actualNonemptyCech_delta_base
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
