import HigherReconstruction.HHBarCharBiLengthCells
import HigherReconstruction.HHBarCharBiUnitFrame

/-! Degreewise compatibility of the literal word length splitting with
the actual left and right bimodule actions. This is graded splittability,
not a chain splitting of the filtered differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ}

theorem lengthPick_preservesSupport {P : List A → Prop} (n : ℕ)
    {x : V k A} (hx : x ∈ Supported k P) : lengthPick n x ∈ Supported k P := by
  refine (Finsupp.mem_supported' k _).mpr fun i hi => ?_
  have h := (Finsupp.mem_supported' k x).mp hx i hi
  rw [lengthPick_coeff,h,ite_self]

theorem lengthPick_preservesPiece (n : ℕ) {q : ℤ} {x : V k A} (hx : x ∈ piece k g q) :
    lengthPick n x ∈ piece k g q :=
  by
    have hg : x ∈ Supported k (fun w : List A => degree g w = q-2) := hx.2
    exact ⟨lengthPick_preservesSupport n hx.1,
      (lengthPick_preservesSupport n hg :
        lengthPick n x ∈ Supported k (fun w : List A => degree g w = q-2))⟩

variable (D : RawDG k g)

theorem lengthPick_leftAction (n : ℕ) (u : L k A) {x : V k A} (hx : x ∈ AtLeast k A 2) :
    lengthPick (n+2) (left D u x) = left D u (lengthPick (n+2) x) := by
  apply on_cells (P := fun x => lengthPick (n+2) (left D u x) =
    left D u (lengthPick (n+2) x)) x hx
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add,ha,hb]
  · intro r w hw
    simp only [map_smul,hw]
  · intro a w b
    have e (v : V k A) :
        left D u (letter a * v * letter b) = letter (D.mul u a) * v * letter b := calc
      _ = left D u (letter a * (v * letter b)) := congrArg (left D u) (mul_assoc _ _ _)
      _ = letter (D.mul u a) * (v * letter b) := left_apply D u a (v * letter b)
      _ = _ := (mul_assoc _ _ _).symm
    rw [e w,lengthPick_cell,lengthPick_cell,e (lengthPick n w)]

theorem lengthPick_rightAction (n : ℕ) (u : L k A) {x : V k A} (hx : x ∈ AtLeast k A 2) :
    lengthPick (n+2) (right D (θ g 1 u) x) = right D (θ g 1 u) (lengthPick (n+2) x) := by
  apply on_cells (P := fun x => lengthPick (n+2) (right D (θ g 1 u) x) =
    right D (θ g 1 u) (lengthPick (n+2) x)) x hx
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add,ha,hb]
  · intro r w hw
    simp only [map_smul,hw]
  · intro a w b
    simp only [right_apply,lengthPick_cell]

theorem lengthPick_unitFrame (E : StrictUnit D) (n : ℕ) (x : V k A) :
    lengthPick (n+2) (unitFrame E x) = unitFrame E (lengthPick n x) := by
  simp only [unitFrame_apply,lengthPick_cell]

theorem readMiddle_lengthPick (E : StrictUnit D) (n : ℕ) (f : Co k A) :
    readMiddle E (f.comp (lengthPick (n+2))) =
      (readMiddle E f).comp (lengthPick n) := by
  apply LinearMap.ext
  intro x
  simp only [readMiddle,LinearMap.comp_apply,lengthPick_unitFrame D]

theorem evaluate_lengthPick_onEnds (m : ℤ) (n : ℕ) (f : Co k A)
    {x : V k A} (hx : x ∈ AtLeast k A 2) :
    evaluate D m f (lengthPick (n+2) x) = evaluate D m (f.comp (lengthPick n)) x := by
  apply on_cells (P := fun x => evaluate D m f (lengthPick (n+2) x) =
    evaluate D m (f.comp (lengthPick n)) x) x hx
  · simp only [map_zero]
  · intro u v hu hv
    simp only [map_add,hu,hv]
  · intro r w hw
    simp only [map_smul,hw]
  · intro a w b
    rw [lengthPick_cell,eval_cell,eval_cell,LinearMap.comp_apply]

#print axioms lengthPick_preservesPiece
#print axioms lengthPick_leftAction
#print axioms lengthPick_rightAction
#print axioms readMiddle_lengthPick
#print axioms evaluate_lengthPick_onEnds
end HigherReconstruction.Characteristic.DiagonalBar
