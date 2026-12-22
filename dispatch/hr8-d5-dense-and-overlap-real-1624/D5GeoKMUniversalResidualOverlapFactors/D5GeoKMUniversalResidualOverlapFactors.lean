import D5GeoKMUniversalResidualRatioValues

/-! On any actual residual pivot, the furthest switched projective ratio
is a multiple of all the others in the intervening interval. These are
identities in the universal whole charts, before any localization. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
universe u
open W4Universal
variable (K : Type u) [CommRing K]

private def multiplyFive (f : Fin 5 → Cartan K) : Cartan K :=
  f 0 * f 1 * f 2 * f 3 * f 4
private theorem multiplyFive_mul (f g : Fin 5 → Cartan K) :
    multiplyFive K f * multiplyFive K g = multiplyFive K (fun k => f k * g k) := by
  unfold multiplyFive
  ring

theorem split_residual_interval_right (a b d : Fin 5) (hab : a ≤ b) (hbd : b ≤ d) :
    rightInterval K a b * rightInterval K b d = rightInterval K a d := by
  let f (k : Fin 5) := if a < k ∧ k ≤ b then ell K k else 1
  let g (k : Fin 5) := if b < k ∧ k ≤ d then ell K k else 1
  let h (k : Fin 5) := if a < k ∧ k ≤ d then ell K k else 1
  change multiplyFive K f * multiplyFive K g = multiplyFive K h
  rw [multiplyFive_mul]
  apply congrArg (multiplyFive K)
  funext k
  by_cases hk : k ≤ b
  · have hkb : ¬ b < k := not_lt_of_ge hk
    have hkd : k ≤ d := hk.trans hbd
    simp [f, g, h, hk, hkb, hkd]
  · have hbk : b < k := lt_of_not_ge hk
    have hak : a < k := lt_of_le_of_lt hab hbk
    simp [f, g, h, hk, hbk, hak]

theorem split_residual_interval_strict (a b d : Fin 5) (hab : a ≤ b) (hbd : b < d) :
    rightInterval K a b * strictBetween K b d = strictBetween K a d := by
  let f (k : Fin 5) := if a < k ∧ k ≤ b then ell K k else 1
  let g (k : Fin 5) := if b < k ∧ k < d then ell K k else 1
  let h (k : Fin 5) := if a < k ∧ k < d then ell K k else 1
  change multiplyFive K f * multiplyFive K g = multiplyFive K h
  rw [multiplyFive_mul]
  apply congrArg (multiplyFive K)
  funext k
  by_cases hk : k ≤ b
  · have hkb : ¬ b < k := not_lt_of_ge hk
    have hkd : k < d := lt_of_le_of_lt hk hbd
    simp [f, g, h, hk, hkb, hkd]
  · have hbk : b < k := lt_of_not_ge hk
    have hak : a < k := lt_of_le_of_lt hab hbk
    simp [f, g, h, hk, hbk, hak]

theorem actual_ratio_right_switch_multiple (r : Fin 5) (j m : Fin 4)
    (hrj : r ≤ j.castSucc) (hjm : j.castSucc ≤ m.castSucc) :
    projectiveValueAt K r m =
      projectiveValueAt K r j * eAtCoeff K r (rightInterval K j.castSucc m.castSucc) := by
  simp only [projectiveValueAt, if_neg (not_lt_of_ge hrj),
    if_neg (not_lt_of_ge (hrj.trans hjm))]
  rw [mul_assoc, ← map_mul, split_residual_interval_right K r j.castSucc m.castSucc hrj hjm]

theorem actual_ratio_left_switch_multiple (r : Fin 5) (j m : Fin 4)
    (hjm : j.castSucc ≤ m.castSucc) (hmr : m.castSucc < r) :
    projectiveValueAt K r j =
      projectiveValueAt K r m * eAtCoeff K r (rightInterval K j.castSucc m.castSucc) := by
  simp only [projectiveValueAt, if_pos (lt_of_le_of_lt hjm hmr), if_pos hmr]
  rw [mul_assoc, ← map_mul, mul_comm (strictBetween K m.castSucc r),
    split_residual_interval_strict K j.castSucc m.castSucc r hjm hmr]

#print axioms split_residual_interval_right
#print axioms split_residual_interval_strict
#print axioms actual_ratio_right_switch_multiple
#print axioms actual_ratio_left_switch_multiple

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
