import HigherReconstruction.DiagonalBRTVBoundedHomUnit
import Mathlib.RingTheory.Finiteness.Defs

/-! Degreewise finite free covers on the actual coherent terms, with
zero rank outside the literal bounded interval. These are not yet a
chain map; the following disk construction assembles them. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {S : Type u} [CommRing S]

private abbrev FreeSlotChoice31 (A : BoundedCoh S) (i : ℤ) :=
  Σ n : ℕ, {p : (Fin n → S) →ₗ[S] A.cochain.X i // Function.Surjective p}

private def freeSlotChoice31 (A : BoundedCoh S) (i : ℤ) : FreeSlotChoice31 A i :=
  if h : i < A.lower ∨ A.upper < i then
    ⟨0,⟨0,by
      letI : Subsingleton (A.cochain.X i) := A.outside i h
      intro x
      exact ⟨0,Subsingleton.elim _ _⟩⟩⟩
  else by
    letI : Module.Finite S (A.cochain.X i) := A.finiteTerm i
    let p := Module.Finite.exists_fin' S (A.cochain.X i)
    exact ⟨Classical.choose p,⟨Classical.choose (Classical.choose_spec p),
      Classical.choose_spec (Classical.choose_spec p)⟩⟩

abbrev nativeFreeSlot31 (A : BoundedCoh S) (i : ℤ) := Fin (freeSlotChoice31 A i).1 → S

def nativeFreeSlotProj31 (A : BoundedCoh S) (i : ℤ) :
    nativeFreeSlot31 A i →ₗ[S] A.cochain.X i :=
  (freeSlotChoice31 A i).2.val

theorem nativeFreeSlotProj_onto31 (A : BoundedCoh S) (i : ℤ) :
    Function.Surjective (nativeFreeSlotProj31 A i) :=
  (freeSlotChoice31 A i).2.property

theorem nativeFreeSlot_outside31 (A : BoundedCoh S) (i : ℤ)
    (h : i < A.lower ∨ A.upper < i) : Subsingleton (nativeFreeSlot31 A i) := by
  have h0 : (freeSlotChoice31 A i).1 = 0 := by rw [freeSlotChoice31,dif_pos h]
  change Subsingleton (Fin (freeSlotChoice31 A i).1 → S)
  rw [h0]
  exact ⟨fun x y => funext fun j => Fin.elim0 j⟩

def nativeFreeSlotCast31 (A : BoundedCoh S) {i j : ℤ} (h : i = j) :
    nativeFreeSlot31 A i ≃ₗ[S] nativeFreeSlot31 A j := by
  cases h
  exact LinearEquiv.refl _ _

theorem nativeFreeSlotProj_cast31 (A : BoundedCoh S) {i j : ℤ} (h : i = j)
    (x : nativeFreeSlot31 A i) :
    nativeFreeSlotProj31 A j (nativeFreeSlotCast31 A h x) =
      castComponent A h (nativeFreeSlotProj31 A i x) := by
  cases h
  rfl

#print axioms nativeFreeSlotProj31
#print axioms nativeFreeSlotProj_onto31
#print axioms nativeFreeSlot_outside31
#print axioms nativeFreeSlotProj_cast31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
