import HigherReconstruction.PaperJoins.Sec025COSOrdinaryNestedPhysicalBarSite

/-! Public outer Taylor reader for the unmodified, already installed 131
module. It uses only its literal public outer sum and the original W row;
it does not refer to private names or rerun the nested tensor proof. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}

theorem actualOrdinaryCOS_pastedOuterTaylor_native21 (W : Objectwise H g u m) {I S T J : O}
    (l : {w : List A // H.Path I S w}) (r : {w : List A // H.Path T J w}) (y : HomLabel H S T →₀ k) :
    actualOrdinaryCOS_pastedOuterTaylor21 W l r y =
      taylor (-m) ((word l.val * letter (mixed H S T y)) * word r.val) := by
  let F := actualOrdinaryCOS_pastedOuterTaylor21 W l r
  let G := (taylor (-m)).comp ((BarMarked.rightMul (word (k:=k) r.val)).comp
    ((BarMarked.leftMul (word l.val)).comp (letter.comp (mixed H S T))))
  have h : F = G := by
    apply (Module.Basis.ofRepr (LinearEquiv.refl k (HomLabel H S T →₀ k))).ext
    intro a
    change (Finsupp.linearCombination k _) (Finsupp.single a 1) =
      taylor (-m) ((word l.val * letter (mixed H S T (Finsupp.single a 1))) * word r.val)
    have phase (d : ℤ) : koszulSign k d * koszulSign k d = 1 := by
      unfold koszulSign; split <;> simp
    have words : (word (k:=k) l.val * word [a.val]) * word r.val = word (l.val ++ a.val :: r.val) :=
      (((congrArg (fun z : Words k A => z * word r.val) (word_append l.val [a.val]).symm).trans
        (word_append (l.val++[a.val]) r.val).symm)).trans
        (congrArg (word (k:=k)) (by simp [List.append_assoc]))
    have tw (w : List A) (hn : w ≠ []) : taylor (-m) (word w) = -(m w) := by
      cases w with
      | nil => exact (hn rfl).elim
      | cons x xs => exact taylor_word (-m) (x::xs)
    rw [Finsupp.linearCombination_single,one_smul,actualOrdinaryCOSSourceOp_coordinates21,
      smul_smul,neg_mul,phase,neg_one_smul,mixed,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      letter_single,one_smul,words,tw _ (by simp)]
  exact LinearMap.congr_fun h y

#print axioms actualOrdinaryCOS_pastedOuterTaylor_native21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end