import Mathlib.GroupTheory.Perm.Fin

/-! The oriented minor of a permutation after one deleted position.
Moving the two deleted positions to zero by the native Fin.cycleRange
reduces to decomposeFin at zero. Its minor reads the actual succAbove
embeddings and carries the cofactor sign. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

private def nativeCechDeletionConjugate {n : ℕ}
    (p : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  ((j.cycleRange.symm).trans p).trans (p j).cycleRange

def nativeCechPermutationMinor {n : ℕ}
    (p : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) : Equiv.Perm (Fin n) :=
  (Equiv.Perm.decomposeFin (nativeCechDeletionConjugate p j)).2

private theorem nativeCechDeletionConjugate_zero {n : ℕ}
    (p : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    nativeCechDeletionConjugate p j 0 = 0 := by
  change (p j).cycleRange (p (j.cycleRange.symm 0)) = 0
  rw [Fin.cycleRange_symm_zero, Fin.cycleRange_self]

private theorem nativeCechDeletionConjugate_decompose {n : ℕ}
    (p : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    Equiv.Perm.decomposeFin.symm (0, nativeCechPermutationMinor p j) =
      nativeCechDeletionConjugate p j := by
  let e : Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) :=
    Equiv.Perm.decomposeFin
  let q := nativeCechDeletionConjugate p j
  let a := e q
  have ha : e.symm a = q := e.symm_apply_apply q
  have h₀ : a.1 = 0 := by
    calc
      a.1 = e.symm (a.1, a.2) 0 :=
        (Equiv.Perm.decomposeFin_symm_apply_zero a.1 a.2).symm
      _ = q 0 := congrArg (fun u : Equiv.Perm (Fin (n + 1)) => u 0) ha
      _ = 0 := nativeCechDeletionConjugate_zero p j
  change e.symm (0, a.2) = q
  rw [← h₀]
  exact ha

theorem nativeCechPermutationMinor_succAbove {n : ℕ}
    (p : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) (i : Fin n) :
    (p j).succAbove (nativeCechPermutationMinor p j i) = p (j.succAbove i) := by
  have hs : nativeCechDeletionConjugate p j i.succ = (nativeCechPermutationMinor p j i).succ := by
    rw [← nativeCechDeletionConjugate_decompose p j,
      Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  have hw :
      nativeCechDeletionConjugate p j i.succ = (p j).cycleRange (p (j.succAbove i)) := by
    change (p j).cycleRange (p (j.cycleRange.symm i.succ)) = _
    rw [Fin.cycleRange_symm_succ]
  apply (p j).cycleRange.injective
  rw [Fin.cycleRange_succAbove]
  exact hs.symm.trans hw

theorem nativeCechPermutationMinor_sign_units {n : ℕ}
    (p : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (-1 : ℤˣ) ^ (j : ℕ) * Equiv.Perm.sign (nativeCechPermutationMinor p j) =
      Equiv.Perm.sign p * (-1 : ℤˣ) ^ (p j : ℕ) := by
  have h : Equiv.Perm.sign (nativeCechDeletionConjugate p j) =
      Equiv.Perm.sign (nativeCechPermutationMinor p j) := by
    rw [← nativeCechDeletionConjugate_decompose p j, Equiv.Perm.decomposeFin.symm_sign,
      if_pos rfl, one_mul]
  have h' : Equiv.Perm.sign (nativeCechDeletionConjugate p j) =
      (-1 : ℤˣ) ^ (p j : ℕ) * (Equiv.Perm.sign p * (-1 : ℤˣ) ^ (j : ℕ)) := by
    simp only [nativeCechDeletionConjugate, Equiv.Perm.sign_trans, Equiv.Perm.sign_symm,
      Fin.sign_cycleRange]
  rw [← h, h']
  let a : ℤˣ := (-1) ^ (j : ℕ)
  let b : ℤˣ := (-1) ^ (p j : ℕ)
  let c : ℤˣ := Equiv.Perm.sign p
  have ha : a * a = 1 := by
    have hz : a * a⁻¹ = 1 := by simp
    simpa only [Int.units_inv_eq_self] using hz
  change a * (b * (c * a)) = c * b
  calc
    a * (b * (c * a)) = (a * a) * (c * b) := by ac_rfl
    _ = c * b := by rw [ha, one_mul]

theorem nativeCechPermutationMinor_sign {n : ℕ}
    (p : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign (nativeCechPermutationMinor p j) : ℤ) =
      (Equiv.Perm.sign p : ℤ) * (-1 : ℤ) ^ (p j : ℕ) := by
  have h := congrArg (fun a : ℤˣ => Units.coeHom ℤ a) (nativeCechPermutationMinor_sign_units p j)
  simpa only [map_mul, map_pow] using h

#print axioms nativeCechPermutationMinor
#print axioms nativeCechPermutationMinor_succAbove
#print axioms nativeCechPermutationMinor_sign_units
#print axioms nativeCechPermutationMinor_sign
end HigherReconstruction.D5ActualAffine
end
