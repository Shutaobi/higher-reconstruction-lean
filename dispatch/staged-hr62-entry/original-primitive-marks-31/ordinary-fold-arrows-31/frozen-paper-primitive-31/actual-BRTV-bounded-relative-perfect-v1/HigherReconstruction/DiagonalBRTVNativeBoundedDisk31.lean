import HigherReconstruction.DiagonalBRTVNativeBoundedFreeSlots31
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! Assemble bounded projective disks on the actual selected slots.
Degree i contains the head at i and the trailing copy from i-1.
Its differential carries the first copy into the second slot. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower (Cochain)
universe u
variable {S : Type u} [CommRing S]

private def nativeDiskProductIso31 (S : Type u) [CommRing S] (m n : ℕ) :
    ((Fin m ⊕ Fin n) → S) ≃ₗ[S] ((Fin m → S) × (Fin n → S)) where
  toFun f := (fun a => f (.inl a),fun b => f (.inr b))
  invFun z := Sum.elim z.1 z.2
  left_inv f := funext fun j => by cases j <;> rfl
  right_inv := by rintro ⟨x,y⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev nativeDiskTerm31 (A : BoundedCoh S) (i : ℤ) :=
  nativeFreeSlot31 A i × nativeFreeSlot31 A (i-1)

def nativeDiskPrevNext31 (i : ℤ) : i = (i+1)-1 := by omega

def nativeDiskCochain31 (A : BoundedCoh S) : Cochain.{u,u} S where
  X := nativeDiskTerm31 A
  d i := (0 : nativeDiskTerm31 A i →ₗ[S] nativeFreeSlot31 A (i+1)).prod
    ((nativeFreeSlotCast31 A (nativeDiskPrevNext31 i)).toLinearMap.comp (LinearMap.fst S _ _))
  dd i x := by
    change ((0 : nativeFreeSlot31 A (i+1+1)),
       nativeFreeSlotCast31 A (nativeDiskPrevNext31 (i+1))
         (0 : nativeFreeSlot31 A (i+1))) = (0,0)
    exact Prod.ext rfl (map_zero _)

def nativeBoundedDisk31 (A : BoundedCoh S) : BoundedCoh S where
  cochain := nativeDiskCochain31 A
  finiteTerm i := by
    change Module.Finite S (nativeDiskTerm31 A i)
    let e : _ ≃ₗ[S] nativeDiskTerm31 A i := nativeDiskProductIso31 S _ _
    exact Module.Finite.of_surjective e.toLinearMap e.surjective
  lower := A.lower
  upper := A.upper+1
  outside i h := by
    change i < A.lower ∨ A.upper+1 < i at h
    have h₀ : i < A.lower ∨ A.upper < i := by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have h₁ : i-1 < A.lower ∨ A.upper < i-1 := by
      rcases h with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    letI : Subsingleton (nativeFreeSlot31 A i) := nativeFreeSlot_outside31 A i h₀
    letI : Subsingleton (nativeFreeSlot31 A (i-1)) := nativeFreeSlot_outside31 A (i-1) h₁
    change Subsingleton (nativeDiskTerm31 A i)
    infer_instance

theorem nativeDiskTerm_free31 (A : BoundedCoh S) (i : ℤ) :
    Module.Free S ((nativeBoundedDisk31 A).cochain.X i) := by
  change Module.Free S (nativeDiskTerm31 A i)
  exact Module.Free.of_equiv (nativeDiskProductIso31 S _ _)

theorem nativeBoundedDisk_projective31 (A : BoundedCoh S) :
    NativeBoundedProjective31 (nativeBoundedDisk31 A) := by
  intro i
  letI : Module.Free S ((nativeBoundedDisk31 A).cochain.X i) := nativeDiskTerm_free31 A i
  infer_instance

#print axioms nativeDiskCochain31
#print axioms nativeBoundedDisk31
#print axioms nativeDiskTerm_free31
#print axioms nativeBoundedDisk_projective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
