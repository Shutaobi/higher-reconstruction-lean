import HigherReconstruction.HHBarCharPrismOriginalWordAppend31

/-! The prefix continuation of the original inside-cons formula,
and literal linearity in one fixed tagged letter. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k]

def originalPrismWordSignedPrefix31 (g : A → ℤ) (pre : Path k A) : Path k A :=
  pre.map (fun a => (parityX g a.1, a.2))

theorem originalPrismWordSignedPrefix_stop31 (g : A → ℤ) (i : Bool) (pre : Path k A) :
    stop i (originalPrismWordSignedPrefix31 g pre) = stop i pre := by
  induction pre generalizing i with
  | nil => rfl
  | cons a pre ih =>
    rcases a with ⟨_, j⟩
    change stop j (originalPrismWordSignedPrefix31 g pre) = stop j pre
    exact ih j

theorem originalPrismWordSignedPrefix_continuation31 (g : A → ℤ)
    (F : Path k A → L k A) (a : L k A) (j : Bool) (pre post : Path k A) :
    F (originalPrismWordSignedPrefix31 g ((a, j) :: pre) ++ post) =
      (fun v => F ((parityX g a, j) :: v)) (originalPrismWordSignedPrefix31 g pre ++ post) := rfl

private theorem originalPrismWordSlot_evalContext31 (F : Family k A) (i j : Bool)
    (pre post : Path k A) (x : L k A) :
    ev F i (pre ++ ((x, j) :: post)) =
      F i (labels pre ++ (j :: labels post)) (tensor pre * (letter x * tensor post)) := by
  have hLabels : labels (pre ++ ((x, j) :: post)) = labels pre ++ (j :: labels post) := by
    simp [labels]
  rw [ev, hLabels, originalPrismWord_tensor_append31, tensor_cons]

def originalPrismWordSlotLinear31 (F : Family k A) (i j : Bool) (pre post : Path k A) :
    L k A →ₗ[k] L k A where
  toFun x := ev F i (pre ++ ((x, j) :: post))
  map_add' x y := by
    change ev F i (pre ++ ((x + y, j) :: post)) =
      ev F i (pre ++ ((x, j) :: post)) + ev F i (pre ++ ((y, j) :: post))
    simp only [originalPrismWordSlot_evalContext31, map_add, add_mul, mul_add]
  map_smul' t x := by
    change ev F i (pre ++ ((t • x, j) :: post)) = t • ev F i (pre ++ ((x, j) :: post))
    simp only [originalPrismWordSlot_evalContext31, map_smul, smul_mul_assoc, mul_smul_comm]

theorem originalPrismWordSlotLinear_apply31 (F : Family k A) (i j : Bool)
    (pre post : Path k A) (x : L k A) :
    originalPrismWordSlotLinear31 F i j pre post x = ev F i (pre ++ ((x, j) :: post)) := rfl

#print axioms originalPrismWordSignedPrefix_stop31
#print axioms originalPrismWordSignedPrefix_continuation31
#print axioms originalPrismWordSlotLinear31
#print axioms originalPrismWordSlotLinear_apply31

end HigherReconstruction.Characteristic.DiagonalBar.Prism
