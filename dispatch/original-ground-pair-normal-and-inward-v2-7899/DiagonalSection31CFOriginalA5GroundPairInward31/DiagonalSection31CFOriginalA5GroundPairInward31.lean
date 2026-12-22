import HigherReconstruction.DiagonalSection31CFOriginalA5GroundPairCoordinates31

/-! The exact inward inequality for an adjacent ground pair keeps the
same chamber on the interior. This checks the ordered labels rather
than postulating that the new slot is already an admissible input. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31A5GroundPairExpand_inward31
    (l : Fin n) (x : OpenChart ℝ b n) (ρ : ℝ)
    (hρ : cf31A5GroundPairInward l x.val ρ) :
    StrictMono (fun i : Fin (n+1) => cf31A5GroundPairExpand l x.val ρ (.inr i)) := by
  intro i j hij
  change cf31A5GroundPairExpand l x.val ρ (.inr i) <
    cf31A5GroundPairExpand l x.val ρ (.inr j)
  by_cases hi : i = l.succ
  · subst i
    have hj : j ≠ l.succ := ne_of_gt hij
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hj
    have hat : l.succ < l.succ.succAbove a := by rwa [ha]
    have hla : l < a := by
      by_contra! h
      rw [Fin.succAbove_succ_of_le _ _ h] at hat
      change a.val ≤ l.val at h
      change l.val + 1 < a.val at hat
      omega
    rw [(cf31A5GroundPairExpand_read31 l x.val ρ).2, ← ha, cf31A5GroundPairExpand_retained31]
    exact hρ.2 a hla
  · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi
    by_cases hj : j = l.succ
    · subst j
      have hat : l.succ.succAbove a < l.succ := by rwa [ha]
      have hal : a ≤ l := by
        by_contra! h
        rw [Fin.succAbove_succ_of_lt _ _ h] at hat
        change l.val < a.val at h
        change a.val + 1 < l.val + 1 at hat
        omega
      rw [← ha, cf31A5GroundPairExpand_retained31, (cf31A5GroundPairExpand_read31 l x.val ρ).2]
      exact lt_of_le_of_lt (x.property.2.2.monotone hal) (lt_add_of_pos_right _ hρ.1)
    · obtain ⟨d, hd⟩ := Fin.exists_succAbove_eq hj
      have hat : l.succ.succAbove a < l.succ.succAbove d := by rwa [ha, hd]
      have had : a < d := by
        by_cases hal : a ≤ l
        · by_cases hdl : d ≤ l
          · rw [Fin.succAbove_succ_of_le _ _ hal, Fin.succAbove_succ_of_le _ _ hdl] at hat
            exact (Fin.castSucc_lt_castSucc_iff).1 hat
          · exact lt_of_le_of_lt hal (lt_of_not_ge hdl)
        · have hla : l < a := lt_of_not_ge hal
          by_cases hdl : d ≤ l
          · rw [Fin.succAbove_succ_of_lt _ _ hla, Fin.succAbove_succ_of_le _ _ hdl] at hat
            change l.val < a.val at hla
            change d.val ≤ l.val at hdl
            change a.val + 1 < d.val at hat
            omega
          · have hld : l < d := lt_of_not_ge hdl
            rw [Fin.succAbove_succ_of_lt _ _ hla, Fin.succAbove_succ_of_lt _ _ hld] at hat
            exact (Fin.succ_lt_succ_iff).1 hat
      rw [← ha, ← hd, cf31A5GroundPairExpand_retained31, cf31A5GroundPairExpand_retained31]
      exact x.property.2.2 had

def cf31A5GroundPairExpandOpen (l : Fin n) (x : OpenChart ℝ b n) (ρ : ℝ)
    (hρ : cf31A5GroundPairInward l x.val ρ) : OpenChart ℝ b (n+1) := by
  refine ⟨cf31A5GroundPairExpand l x.val ρ, ?_, ?_, cf31A5GroundPairExpand_inward31 l x ρ hρ⟩
  · intro i
    rw [cf31A5GroundPairExpand_aerial31]
    exact x.property.1 i
  · intro i j eq
    rw [cf31A5GroundPairExpand_aerial31, cf31A5GroundPairExpand_aerial31] at eq
    exact x.property.2.1 eq

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5GroundPairExpand_inward31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5GroundPairExpandOpen
