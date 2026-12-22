import HigherReconstruction.PaperJoins.Sec025COSTrueBareCobarTwo

/-! Append after the original #6965 two-letter probe in one compilation
unit (or import its centrally confirmed module). The endpoint read has no
ambient identity on its right side: the color-i identity is introduced
only in the additive path category, not in the uncolored raw algebra. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift

open Characteristic.Unfold
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap

theorem originalCOS_bareCobBlock_leftUnit21 {k A O : Type} [Field k]
    {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    (W : Objectwise H g u m) {i j : O} (a : HomLabel H i j) :
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma (fun n : ℤ => {x : A // g x = n-1})) :=
      fun w => Finsupp.mapDomain e (m (w.map e.symm))
    bareCobBlockDifferential21 M [e (u i),e a.val] =
      bareCobOneBlock21 k [e (u i)] * bareCobOneBlock21 k [e a.val] -
        bareCobOneBlock21 k [e a.val] := by
  classical
  let J : ℤ → Type := fun n => {x : A // g x = n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun w => Finsupp.mapDomain e (m (w.map e.symm))
  let ei : HomLabel H i i := ⟨u i,W.unit_src i,W.unit_tgt i⟩
  change bareCobBlockDifferential21 M [e (u i),e a.val] =
    bareCobOneBlock21 k [e (u i)] * bareCobOneBlock21 k [e a.val] -
      bareCobOneBlock21 k [e a.val]
  have pair := originalCOS_bareCobBlock_two21 W ei a
  change bareCobBlockDifferential21 M [e (u i),e a.val] =
    bareCobOneBlockLinear21 k (letter (Finsupp.mapDomain e (m [u i,a.val]))) -
      koszulSign k (g (u i)) •
        (bareCobOneBlock21 k [e (u i)] * bareCobOneBlock21 k [e a.val]) at pair
  have mu : m [u i,a.val] = Finsupp.single a.val (-1:k) := by
    simpa only [a.property.1] using W.lunit a.val
  have sg : koszulSign k (g (u i)) = -1 := by
    simpa only [W.unit_degree] using (show koszulSign k (-1) = -1 by norm_num [koszulSign])
  rw [pair,mu,Finsupp.mapDomain_single,letter_single,map_smul,
    bareCobOneBlockLinear_word21,sg]
  simp only [neg_one_smul]
  abel

#print axioms originalCOS_bareCobBlock_leftUnit21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
