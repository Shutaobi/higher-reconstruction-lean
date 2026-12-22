import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! The two precise finite slot shuffles in the mixed real A.5
collar, with a noncollapsing aerial used as anchor. This is the
sign of the ordered slot permutation, not a boundary orientation
on an assumed compactification. Even outer aerial slots are kept
together as one block. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index

/-- In row order (moving aerial slots; preceding ground slots;
colliding ground slots; following ground slots), move each next
colliding row past exactly the ordered preceding-ground block.
After t steps the first t colliding rows already precede it. -/
def cf31A5MoveGroundPastPrefix31 (ℓ s : ℕ) : Equiv.Perm (Fin (ℓ+s)) :=
  ((List.finRange s).map fun t =>
    let e : Fin (ℓ+1) ↪ Fin (ℓ+s) :=
      ⟨fun j => ⟨t.val+j.val,by
        have ht := t.isLt
        have hj := j.isLt
        omega⟩,
        fun a b h => Fin.ext (Nat.add_left_cancel
          (congrArg (Fin.val : Fin (ℓ+s) → ℕ) h))⟩
    ((Fin.last ℓ).cycleRange).viaFintypeEmbedding e).prod

theorem cf31A5MoveGroundPastPrefix_sign31 (ℓ s : ℕ) :
    Equiv.Perm.sign (cf31A5MoveGroundPastPrefix31 ℓ s) = (-1 : ℤˣ)^(ℓ*s) := by
  unfold cf31A5MoveGroundPastPrefix31
  rw [map_list_prod]
  simp [List.map_map,Function.comp_def,← pow_mul]

/-- Move the outer center past exactly the ℓ preceding real columns.
The identity on other slots is supplied by the same labelled sum
extension, not by treating the collapsed center as a surviving
ordered interior label. -/
def cf31A5MoveCenterPastPrefix31 (ℓ : ℕ) : Equiv.Perm (Fin (ℓ+1)) :=
  (Fin.last ℓ).cycleRange.symm

theorem cf31A5MoveCenterPastPrefix_sign31 (ℓ : ℕ) :
    Equiv.Perm.sign (cf31A5MoveCenterPastPrefix31 ℓ) = (-1 : ℤˣ)^ℓ := by
  simp [cf31A5MoveCenterPastPrefix31]

theorem cf31A5MixedNormalSign_arithmetic31 (ℓ s : ℕ) :
    (-1 : ℤˣ) * (-1 : ℤˣ)^(s+1) *
       (Equiv.Perm.sign (cf31A5MoveGroundPastPrefix31 ℓ s) *
        Equiv.Perm.sign (cf31A5MoveCenterPastPrefix31 ℓ)) =
      (-1 : ℤˣ)^(ℓ*s+ℓ+s) := by
  rw [cf31A5MoveGroundPastPrefix_sign31,cf31A5MoveCenterPastPrefix_sign31]
  calc
    _ = ((-1 : ℤˣ)^2) * ((-1 : ℤˣ)^(ℓ*s+ℓ+s)) := by
      simp only [pow_add,pow_one,pow_succ,pow_zero,one_mul]
      ac_rfl
    _ = _ := by simp

#print axioms cf31A5MoveGroundPastPrefix_sign31
#print axioms cf31A5MoveCenterPastPrefix_sign31
#print axioms cf31A5MixedNormalSign_arithmetic31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index
end
