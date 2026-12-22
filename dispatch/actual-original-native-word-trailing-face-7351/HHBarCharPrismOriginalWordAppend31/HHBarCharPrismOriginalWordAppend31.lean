import HigherReconstruction.HHBarCharPrismFace

/-! The original tagged path operations at a cut, and their exact
trailing-face read on a literal snoc. No native hypothesis here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ}

theorem originalPrismWord_tensor_append31 (pre post : Path k A) :
    tensor (pre ++ post) = tensor pre * tensor post := by
  induction pre with
  | nil =>
    change tensor post = (1 : V k A) * tensor post
    exact (one_mul _).symm
  | cons x pre ih =>
    rcases x with ⟨a, j⟩
    rw [List.cons_append, tensor_cons, tensor_cons, ih, mul_assoc]

theorem originalPrismWord_stop_append31 (i : Bool) (pre post : Path k A) :
    stop i (pre ++ post) = stop (stop i pre) post := by
  induction pre generalizing i with
  | nil => rfl
  | cons x pre ih =>
    rcases x with ⟨_, j⟩
    change stop j (pre ++ post) = stop (stop j pre) post
    exact ih j

theorem originalPrismWord_back_snoc31 (D : RawDG k g) (F : Family k A)
    (i : Bool) (w : Path k A) (a : L k A × Bool) :
    back D F i (w ++ [a]) = D.mul (θ g 1 (ev F i w)) a.1 := by
  cases w with
  | nil => rfl
  | cons c v =>
    rw [List.cons_append, back]
    have hLast : (c :: (v ++ [a])).getLast (by simp) = a := by
      change ((c :: v) ++ [a]).getLast (by simp) = a
      simp
    have hDrop : (c :: (v ++ [a])).dropLast = c :: v := by
      change ((c :: v) ++ [a]).dropLast = _
      rw [List.dropLast_concat]
    rw [hLast, hDrop]

#print axioms originalPrismWord_tensor_append31
#print axioms originalPrismWord_stop_append31
#print axioms originalPrismWord_back_snoc31

end HigherReconstruction.Characteristic.DiagonalBar.Prism
