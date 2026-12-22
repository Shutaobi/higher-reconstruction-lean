import HigherReconstruction.LQProof

/-! Exact finite cancellation for the first block in the length-preserving
part of the bare cobar differential. V may be the original path Finsupp;
v (l,r) places the two consecutive nonempty blocks back into that path. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open Characteristic.Unfold BarTriangular BarCoderivation BarMarked

theorem originalCOS_firstGap_nativeSplitSum21 {k A V : Type} [Field k]
    [AddCommGroup V] [Module k V] (g : A → ℤ) (a b : A) (t : List A)
    (v : List A × List A → V) :
    let good := fun z : List A × List A => !z.1.isEmpty && !z.2.isEmpty
    koszulSign k (g a + 1) •
      (((splits (a :: b :: t)).filter good).map
        (fun z => (-koszulSign k (degree g z.1)) • v z)).sum =
      v ([a], b :: t) +
        (((splits (b :: t)).filter good).map
          (fun z => koszulSign k (degree g z.1) • v (a :: z.1, z.2))).sum := by
  let good := fun z : List A × List A => !z.1.isEmpty && !z.2.isEmpty
  let E (x : A) (z : List A × List A) := (x :: z.1, z.2)
  let F := fun z : List A × List A => (-koszulSign k (degree g z.1)) • v z
  let G := fun z : List A × List A => koszulSign k (degree g z.1) • v (E a z)
  change koszulSign k (g a + 1) • (((splits (a :: b :: t)).filter good).map F).sum =
    v ([a], b :: t) + (((splits (b :: t)).filter good).map G).sum
  have tail (xs : List (List A × List A)) :
      (((xs.map (E b)).map (E a)).filter good) =
        (((xs.map (E b)).filter good).map (E a)) := by
    induction xs with
    | nil => rfl
    | cons z zs ih =>
      rcases z with ⟨l,r⟩
      cases r with
      | nil => exact ih
      | cons x u => exact congrArg (List.cons (a :: b :: l, x :: u)) ih
  have proper : (splits (a :: b :: t)).filter good =
      ([a], b :: t) :: (((splits (b :: t)).filter good).map (E a)) :=
    congrArg (List.cons ([a], b :: t)) (tail (splits t))
  have s1 : koszulSign k (1 : ℤ) = -1 := by norm_num [koszulSign]
  have hs : koszulSign k (g a + 1) = -koszulSign k (g a) := by
    rw [koszulSign_add,s1,mul_neg_one]
  have sq : koszulSign k (g a) * koszulSign k (g a) = (1 : k) := by
    unfold koszulSign
    split <;> simp
  have coeff (d : ℤ) : koszulSign k (g a + 1) * (-koszulSign k (g a + d)) =
      koszulSign k d := by
    rw [hs,koszulSign_add]
    calc
      (-koszulSign k (g a)) * (-(koszulSign k (g a) * koszulSign k d)) =
          (koszulSign k (g a) * koszulSign k (g a)) * koszulSign k d := by ring
      _ = _ := by rw [sq,one_mul]
  have pivot : koszulSign k (g a + 1) * (-koszulSign k (degree g [a])) = 1 := by
    rw [show degree g [a] = g a by simp [degree],hs,neg_mul_neg]
    exact sq
  have total (xs : List (List A × List A)) :
      koszulSign k (g a + 1) • (((xs.map (E a)).map F).sum) = (xs.map G).sum := by
    induction xs with
    | nil => exact smul_zero _
    | cons z zs ih =>
      change koszulSign k (g a + 1) • (F (E a z) + (((zs.map (E a)).map F).sum)) =
        G z + (zs.map G).sum
      rw [smul_add,ih]
      apply congrArg (fun x : V => x + (zs.map G).sum)
      change koszulSign k (g a + 1) •
        ((-koszulSign k (degree g (a :: z.1))) • v (E a z)) =
        koszulSign k (degree g z.1) • v (E a z)
      rw [smul_smul,show degree g (a :: z.1) = g a + degree g z.1 by rfl,coeff]
  rw [proper]
  change koszulSign k (g a + 1) •
      (F ([a], b :: t) + (((((splits (b :: t)).filter good).map (E a)).map F).sum)) =
    v ([a], b :: t) + (((splits (b :: t)).filter good).map G).sum
  rw [smul_add,total]
  apply congrArg (fun x : V => x + (((splits (b :: t)).filter good).map G).sum)
  change koszulSign k (g a + 1) •
    ((-koszulSign k (degree g [a])) • v ([a], b :: t)) = v ([a], b :: t)
  rw [smul_smul,pivot,one_smul]

#print axioms originalCOS_firstGap_nativeSplitSum21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
