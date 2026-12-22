import HigherReconstruction.PaperJoins.Sec025COSOrdinarySourceMixedFiber

/-! Unsuspended strict units on the actual original mixed table. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open BarTriangular BarVariation BarCoderivation BarMarked Characteristic.Unfold
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

/-- The left unit lives at the actual source vertex in the project's
left-to-right word order; μ₂ of its literal singleton is the same a. -/
theorem actualOrdinaryCOS_left_mark21 (W : Objectwise H g u m) (a : A) :
    mixed H (H.source a) (H.target a)
      (actualOrdinaryCOSSourceOp21 W [u (H.source a),a]
        (.cons (W.unit_src _) (W.unit_tgt _) (.cons rfl rfl (.nil _)))).val =
      Finsupp.single a (1:k) := by
  rw [actualOrdinaryCOSSourceOp_coordinates21,W.lunit]
  have sign : cosDesuspGamma21 g [u (H.source a),a] = -1 := by
    simp [cosDesuspGamma21,W.unit_degree]
  rw [sign,Finsupp.smul_single']
  change Finsupp.single a ((-1:k) * -1) = Finsupp.single a 1
  simp

/-- At the right vertex the two Koszul factors cancel, for arbitrary
suspended degree g(a), not just when the given label has even degree. -/
theorem actualOrdinaryCOS_right_mark21 (W : Objectwise H g u m) (a : A) :
    mixed H (H.source a) (H.target a)
      (actualOrdinaryCOSSourceOp21 W [a,u (H.target a)]
        (.cons rfl rfl (.cons (W.unit_src _) (W.unit_tgt _) (.nil _)))).val =
      Finsupp.single a (1:k) := by
  rw [actualOrdinaryCOSSourceOp_coordinates21,W.runit]
  have sign : cosDesuspGamma21 g [a,u (H.target a)] = g a := by
    simp [cosDesuspGamma21]
  rw [sign,Finsupp.smul_single']
  apply congrArg (Finsupp.single a)
  by_cases h : g a % 2 = 0
  · simp [koszulSign,h]
  · simp [koszulSign,h]

/-- Actual zero in the homogeneous output Hom, not only after a further
evaluation. Includes the unary marked case and every higher marked case. -/
theorem actualOrdinaryCOS_nonstrictArity_mark_zero21 (W : Objectwise H g u m)
    {i j : O} {w : List A} (p : H.Path i j w)
    (hit : ∃ v, u v ∈ w) (hn : w.length ≠ 2) :
    actualOrdinaryCOSSourceOp21 W w p = 0 := by
  apply Subtype.ext
  change koszulSign k (cosDesuspGamma21 g w) • restrictRow H i j (m w) = 0
  rw [W.vanish w hit hn]
  simp [restrictRow]

#print axioms actualOrdinaryCOS_left_mark21
#print axioms actualOrdinaryCOS_right_mark21
#print axioms actualOrdinaryCOS_nonstrictArity_mark_zero21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end