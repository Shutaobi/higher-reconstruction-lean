import HigherReconstruction.ContactNormalizedBarWords

/-! Actual outer tensors and merged slots for weighted normalized words.
Faces are evaluated on raw homogeneous entries and placed in the normalized
target.  No claim here that each merge separately descends from the quotient. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar

open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
  HigherReconstruction.ContactFormal.BarAdjacent

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

abbrev Outer (k A : Type) [Field k] [Ring A] [Algebra k A] (n : ℕ) :=
  A ⊗[k] (Word k A n ⊗[k] A)

def outer {n : ℕ} (a : A) (w : Word k A n) (b : A) : Outer k A n :=
  a ⊗ₜ[k] (w ⊗ₜ[k] b)

def outerSlot {n : ℕ} (a b : A) : Word k A n →ₗ[k] Outer k A n :=
  (TensorProduct.mk k A (Word k A n ⊗[k] A) a).comp
    ((TensorProduct.mk k (Word k A n) A).flip b)

@[simp] theorem outerSlot_apply {n : ℕ} (a b : A) (w : Word k A n) :
    outerSlot a b w = outer a w b := rfl

def keep {n : ℕ} (i j : Fin n) (ne : j ≠ i) : Outside i.castSucc i.succ := by
  have hne : j.val ≠ i.val := fun h => ne (Fin.ext h)
  refine ⟨⟨if j.val < i.val then j.val else j.val+1, ?_⟩, ?_, ?_⟩
  · split <;> omega
  · intro e
    have H := congrArg Fin.val e
    change (if j.val < i.val then j.val else j.val+1) = i.val at H
    split at H <;> omega
  · intro e
    have H := congrArg Fin.val e
    change (if j.val < i.val then j.val else j.val+1) = i.val+1 at H
    split at H <;> omega

def keptWord {n : ℕ} (i : Fin n) (v : Fin (n+1) → A)
    (ctx : Outside i.castSucc i.succ → Fin (n+1)) (j : Fin n) : A :=
  if h : j = i then 0 else v (ctx (keep i j h))

def trim {n : ℕ} (i : Fin n) (v : Fin (n+1) → A)
    (ctx : Outside i.castSucc i.succ → Fin (n+1)) : A →ₗ[k] Outer k A n :=
  (outerSlot 1 1).comp
    (((PiTensorProduct.tprod k).compLinearMap (fun _ => norm (k:=k) (A:=A))).toLinearMap
      (keptWord i v ctx) i)

@[simp] theorem trim_apply {n : ℕ} (i : Fin n) (v : Fin (n+1) → A)
    (ctx : Outside i.castSucc i.succ → Fin (n+1)) (a : A) :
    trim (k:=k) i v ctx a =
      outer 1 (letterTensor (Function.update (keptWord i v ctx) i a)) 1 := rfl

def prefixDegree {n : ℕ} (i : Fin n) (d : Fin (n+1) → ℤ)
    (ctx : Outside i.castSucc i.succ → Fin (n+1)) : ℤ :=
  ∑ j : Fin n, if h : j.val < i.val then
    d (ctx (keep i j (fun e => h.ne (congrArg Fin.val e)))) - 1 else 0

variable [CharZero k] {C : Type} [Fintype C] [DecidableEq C]

def leftFace {n : ℕ} (v : C → A) (c : C) (w : Fin n → C) : Outer k A n :=
  outer (v c) (letterTensor (v ∘ w)) 1

def rightFace {n : ℕ} (v : C → A) (c : C) (w : Fin n → C) : Outer k A n :=
  outer 1 (letterTensor (v ∘ w)) (v c)

def evalBoundary {n : ℕ} (d : Fin (n+1) → ℤ) (v : C → A)
    (color : Fin (n+1) → C) (σ : Equiv.Perm (Fin (n+1))) : Outer k A n :=
  (∑ i : Fin n, term i.castSucc i.succ d (v ∘ color)
    (prefixDegree i d) (trim i (v ∘ color)) σ) +
    (early color (leftFace (k:=k) v) σ -
      parity k ((d (σ (Fin.last n))-1) * (∑ j : Fin n, (d (σ j.castSucc) - 1))) •
        late color (rightFace (k:=k) v) σ)

theorem eval_divided_boundary {n : ℕ} (d : Fin (n+1) → ℤ) (v : C → A)
    (color : Fin (n+1) → C)
    (swap : ∀ a b : Fin (n+1), a ≠ b → v (color b) * v (color a) =
      parity k (d a*d b) • (v (color a) * v (color b)))
    (once : ∀ a b : Fin (n+1), a ≠ b → Odd (d a) ∨ Odd (d b)) :
    (divisor (k:=k) (countColor color))⁻¹ •
      (∑ σ : Equiv.Perm (Fin (n+1)), evalBoundary d v color σ) =
    (∑ c : C, weightedRest (k:=k) color (leftFace (k:=k) v) c) -
      (∑ c : C, weightedRest (k:=k) color (rightFace (k:=k) v) c) := by
  exact divided_boundary color d (v ∘ color) (fun i => prefixDegree i d)
    (fun i => trim i (v ∘ color)) swap once (leftFace v) (rightFace v)

#print axioms trim_apply
#print axioms eval_divided_boundary
end HigherReconstruction.ContactFormal.NormalizedBar
