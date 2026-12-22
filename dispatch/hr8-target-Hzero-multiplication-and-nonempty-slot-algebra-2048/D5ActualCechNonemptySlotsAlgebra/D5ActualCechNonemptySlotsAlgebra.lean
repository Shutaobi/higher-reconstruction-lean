import D5ActualCechNonemptySignedBase

/-! The genuine degreewise comparison of finite products is also
multiplicative when each actual local End comparison is an algebra
equivalence. The map uses evaluation on that very ordered slot.
No comparison of the empty chart of the cover is required. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A] {m : ℕ}
variable {E F : Finset (Fin m) → Type u}
variable [∀ s, Ring (E s)] [∀ s, Ring (F s)] [∀ s, Algebra B (E s)] [∀ s, Algebra A (F s)]

private def actualNonemptySlotEvalAlg {n : ℕ} (s : Intersection m n) : Slots E n →ₐ[B] E s.val where
  toFun f := f s
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def actualNonemptyTensorSlotsAlg
    (β : ∀ (s : Finset (Fin m)), s.Nonempty → (A ⊗[B] E s) ≃ₐ[A] F s) (n : ℕ) :
    (A ⊗[B] Slots E n) →ₐ[A] Slots F n := by
  let q (s : Intersection m n) :=
    (β s.val (orderedCechIntersection_nonempty s)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id A A) (actualNonemptySlotEvalAlg s))
  exact
    { toFun x s := q s x
      map_zero' := funext fun s => (q s).map_zero
      map_one' := funext fun s => (q s).map_one
      map_add' x y := funext fun s => (q s).map_add x y
      map_mul' x y := funext fun s => (q s).map_mul x y
      commutes' a := funext fun s => (q s).commutes a }

theorem actualNonemptyTensorSlotsAlg_tmul
    (β : ∀ (s : Finset (Fin m)), s.Nonempty → (A ⊗[B] E s) ≃ₐ[A] F s) (n : ℕ)
    (a : A) (x : Slots E n) (s : Intersection m n) :
    actualNonemptyTensorSlotsAlg β n (a ⊗ₜ[B] x) s =
      β s.val (orderedCechIntersection_nonempty s) (a ⊗ₜ[B] x s) := rfl

variable [∀ s, Algebra B (F s)] [∀ s, IsScalarTower B A (F s)]

theorem actualNonemptyTensorSlotsAlg_reads_linear
    (β : ∀ (s : Finset (Fin m)), s.Nonempty → (A ⊗[B] E s) ≃ₐ[A] F s) (n : ℕ)
    (x : A ⊗[B] Slots E n) :
    actualNonemptyTensorSlotsAlg β n x =
      actualNonemptyBaseSlotsEquiv A (fun s hs => (β s hs).toLinearEquiv.restrictScalars B) n x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    funext s
    rw [actualNonemptyTensorSlotsAlg_tmul, actualNonemptyBaseSlotsEquiv_tmul]
    rfl

def actualNonemptyTensorSlotsAlgEquiv
    (β : ∀ (s : Finset (Fin m)), s.Nonempty → (A ⊗[B] E s) ≃ₐ[A] F s) (n : ℕ) :
    (A ⊗[B] Slots E n) ≃ₐ[A] Slots F n := by
  let e := actualNonemptyBaseSlotsEquiv A (fun s hs => (β s hs).toLinearEquiv.restrictScalars B) n
  have same : (⇑(actualNonemptyTensorSlotsAlg β n) : A ⊗[B] Slots E n → Slots F n) = ⇑e :=
    funext (actualNonemptyTensorSlotsAlg_reads_linear β n)
  exact AlgEquiv.ofBijective (actualNonemptyTensorSlotsAlg β n) (same.symm ▸ e.bijective)

#print axioms actualNonemptyTensorSlotsAlg_tmul
#print axioms actualNonemptyTensorSlotsAlg_reads_linear
#print axioms actualNonemptyTensorSlotsAlgEquiv
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
