import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31

/-! Every actual retained moment-one factor has two different leaf
positions. This is intrinsic to the canonical factor value, even at
a collision of a proper subtree. The original leaf multiplicities
are counted in the mean and in the norm. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31ARRTWEllipsoid_leafSeparation31 {J : Type*} [Fintype J]
    (z : CF31ARRTWEllipsoid J) (i : J) : ∃ j : J, z.val j ≠ z.val i := by
  classical
  by_contra! h
  have hJ : Nonempty J := ⟨i⟩
  letI : Nonempty J := hJ
  have hN : (Fintype.card J : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card J)).ne'
  have e : z.val = fun _ : J => z.val i := funext h
  have h₁ : (Fintype.card J : ℝ) * (z.val i).1 = 0 := by
    calc
      _ = ∑ _j : J, (z.val i).1 := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ = ∑ j : J, (z.val j).1 :=
        (Finset.sum_congr rfl (fun j _ => congrArg Prod.fst (h j))).symm
      _ = 0 := z.property.1
  have h₂ : (Fintype.card J : ℝ) * (z.val i).2 = 0 := by
    calc
      _ = ∑ _j : J, (z.val i).2 := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ = ∑ j : J, (z.val j).2 :=
        (Finset.sum_congr rfl (fun j _ => congrArg Prod.snd (h j))).symm
      _ = 0 := z.property.2.1
  have hz : z.val i = (0 : ℝ × ℝ) :=
    Prod.ext ((mul_eq_zero.mp h₁).resolve_left hN) ((mul_eq_zero.mp h₂).resolve_left hN)
  have hm : (∑ j : J, ((z.val j).1^2 + (z.val j).2^2)) = 1 := z.property.2.2
  rw [e] at hm
  simp [hz] at hm

#print axioms cf31ARRTWEllipsoid_leafSeparation31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
