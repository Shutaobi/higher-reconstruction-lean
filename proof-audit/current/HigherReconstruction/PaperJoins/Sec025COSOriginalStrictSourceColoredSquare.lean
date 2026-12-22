import HigherReconstruction.PaperJoins.Sec025COSGenuinePositiveBarInsertionRead

/-! Append to the genuine positive-bar insertion reader. The already
proved uncoloured Minimal.full is restricted along its actual faithful
coloured endpoint inclusions; the native square itself is not reproved. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open BarTriangular BarVariation BarCoderivation
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

theorem actualCOS_strict_source_colored_square21 (W : Objectwise H g u m) (i j : O) :
    (actualPositiveSignedBar21 H g m i j).comp (actualPositiveSignedBar21 H g m i j) = 0 := by
  let I := originalPositiveIntoWords21 k H i j
  let b := actualPositiveSignedBar21 H g m i j
  let B := insertionBar g (-m)
  have hIB : I.comp b = B.comp I := by
    apply Finsupp.lhom_ext
    intro a c
    have h1 : (I.comp b) (Finsupp.single a (1:k)) = (B.comp I) (Finsupp.single a 1) :=
      (actualPositiveSignedBar_read21 W.typed a).trans
        (congrArg B (originalPositiveIntoWords_atom21 (k:=k) H i j a).symm)
    have h : Finsupp.single a c = c • Finsupp.single a (1:k) := by simp
    rw [h]
    simpa only [map_smul] using congrArg (fun v : Words k A => c • v) h1
  have hB (y : Words k A) : B (B y) = 0 := by
    have h := LinearMap.congr_fun W.minimal.full y
    change insertionBar g m (insertionBar g m y) = 0 at h
    simpa only [B,signed_insert,LinearMap.neg_apply,map_neg,neg_neg] using h
  apply LinearMap.ext
  intro x
  apply (originalPositiveWords_leftInverse21 (k:=k) H i j).injective
  change I (b (b x)) = I 0
  rw [map_zero]
  calc
    I (b (b x)) = B (I (b x)) := LinearMap.congr_fun hIB (b x)
    _ = B (B (I x)) := congrArg B (LinearMap.congr_fun hIB x)
    _ = 0 := hB _

#print axioms actualCOS_strict_source_colored_square21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end