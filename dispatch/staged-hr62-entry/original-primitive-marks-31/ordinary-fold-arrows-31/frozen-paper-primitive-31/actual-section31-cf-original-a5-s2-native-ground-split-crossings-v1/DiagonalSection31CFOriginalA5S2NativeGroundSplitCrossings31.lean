import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Sign of the actual ordered ground-block permutation. The map sends
a position after moving the colliding block to the position of the
same literal label in the before-order. Its inversions are exactly
one per pair (inner ground label, preceding outer ground label). -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index

def cf31A5GroundSplitOrder31 (ℓ s : ℕ) : Equiv.Perm (Fin (ℓ+s)) :=
  (finCongr (Nat.add_comm ℓ s)).trans
    ((finSumFinEquiv : Fin s ⊕ Fin ℓ ≃ Fin (s+ℓ)).symm.trans
      ((Equiv.sumComm (Fin s) (Fin ℓ)).trans (finSumFinEquiv : Fin ℓ ⊕ Fin s ≃ Fin (ℓ+s))))

private theorem cf31A5GroundSplitOrder_left31 (ℓ s : ℕ) (i : Fin s) :
    cf31A5GroundSplitOrder31 ℓ s (Fin.cast (Nat.add_comm s ℓ) (Fin.castAdd ℓ i)) =
      Fin.natAdd ℓ i := by
  have he : (finCongr (Nat.add_comm ℓ s)) (Fin.cast (Nat.add_comm s ℓ) (Fin.castAdd ℓ i)) =
      Fin.castAdd ℓ i := Fin.ext rfl
  unfold cf31A5GroundSplitOrder31
  change finSumFinEquiv (Equiv.sumComm _ _ (finSumFinEquiv.symm
    ((finCongr (Nat.add_comm ℓ s)) (Fin.cast (Nat.add_comm s ℓ) (Fin.castAdd ℓ i))))) = _
  rw [he,finSumFinEquiv_symm_apply_castAdd]
  rfl

private theorem cf31A5GroundSplitOrder_right31 (ℓ s : ℕ) (j : Fin ℓ) :
    cf31A5GroundSplitOrder31 ℓ s (Fin.cast (Nat.add_comm s ℓ) (Fin.natAdd s j)) =
      Fin.castAdd s j := by
  have he : (finCongr (Nat.add_comm ℓ s)) (Fin.cast (Nat.add_comm s ℓ) (Fin.natAdd s j)) =
      Fin.natAdd s j := Fin.ext rfl
  unfold cf31A5GroundSplitOrder31
  change finSumFinEquiv (Equiv.sumComm _ _ (finSumFinEquiv.symm
    ((finCongr (Nat.add_comm ℓ s)) (Fin.cast (Nat.add_comm s ℓ) (Fin.natAdd s j))))) = _
  rw [he,finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem cf31A5GroundSplitOrder_crossings31 (ℓ s : ℕ) (i j : Fin (ℓ+s)) (hij : i < j) :
    (cf31A5GroundSplitOrder31 ℓ s j < cf31A5GroundSplitOrder31 ℓ s i) ↔ i.val < s ∧ s ≤ j.val := by
  constructor
  · intro h
    let a : Fin (s+ℓ) := Fin.cast (Nat.add_comm ℓ s) i
    let b : Fin (s+ℓ) := Fin.cast (Nat.add_comm ℓ s) j
    obtain ⟨A,eA⟩ := (finSumFinEquiv : Fin s ⊕ Fin ℓ ≃ Fin (s+ℓ)).surjective a
    obtain ⟨B,eB⟩ := (finSumFinEquiv : Fin s ⊕ Fin ℓ ≃ Fin (s+ℓ)).surjective b
    have iE : i = Fin.cast (Nat.add_comm s ℓ) (finSumFinEquiv A) :=
      Fin.ext (congrArg Fin.val eA).symm
    have jE : j = Fin.cast (Nat.add_comm s ℓ) (finSumFinEquiv B) :=
      Fin.ext (congrArg Fin.val eB).symm
    rcases A with I | I <;> rcases B with J | J
    · rw [iE,jE] at hij h
      rw [finSumFinEquiv_apply_left,finSumFinEquiv_apply_left,
        cf31A5GroundSplitOrder_left31,cf31A5GroundSplitOrder_left31] at h
      change ℓ+J.val < ℓ+I.val at h
      change I.val < J.val at hij
      omega
    · rw [iE,jE]
      change I.val < s ∧ s ≤ s+J.val
      exact ⟨I.isLt,Nat.le_add_right _ _⟩
    · rw [iE,jE] at hij
      change s+I.val < J.val at hij
      have hJ := J.isLt
      omega
    · rw [iE,jE] at hij h
      rw [finSumFinEquiv_apply_right,finSumFinEquiv_apply_right,
        cf31A5GroundSplitOrder_right31,cf31A5GroundSplitOrder_right31] at h
      change J.val < I.val at h
      change s+I.val < s+J.val at hij
      omega
  · rintro ⟨hi,hj⟩
    let I : Fin s := ⟨i.val,hi⟩
    let J : Fin ℓ := ⟨j.val-s,by have hj' := j.isLt; omega⟩
    have iE : i = Fin.cast (Nat.add_comm s ℓ) (Fin.castAdd ℓ I) := Fin.ext rfl
    have jE : j = Fin.cast (Nat.add_comm s ℓ) (Fin.natAdd s J) := Fin.ext (by
      change j.val = s+(j.val-s)
      omega)
    rw [iE,jE,cf31A5GroundSplitOrder_left31,cf31A5GroundSplitOrder_right31]
    change J.val < ℓ+I.val
    have hJ := J.isLt
    omega

#print axioms cf31A5GroundSplitOrder_crossings31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index
end
