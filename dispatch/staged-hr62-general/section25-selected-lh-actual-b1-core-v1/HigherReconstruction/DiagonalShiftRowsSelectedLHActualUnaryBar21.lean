import HigherReconstruction.LYNamed
import HigherReconstruction.BarNormalizedDefect

/-! The fixed unary differential of the original mixed bar model.
Factor its cogenerator through the native length-one read, so the
subsequent relative comparison does not assume composability of
every raw word. The binary part is deliberately absent here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

theorem selectedUnaryTaylor_core21 {k A B : Type*} [Field k]
    (f : List A → Letters k B) (long : ∀ a b w, f (a::b::w) = 0) :
    taylor f = (unary f).comp corestrict := by
  apply HHBarMap.ext_word
  intro w
  cases w with
  | nil => simp only [taylor_word, LinearMap.comp_apply, corestrict_word, map_zero]
  | cons a w =>
      cases w with
      | nil =>
          simp only [taylor_word, LinearMap.comp_apply, corestrict_word, unary_single]
      | cons b w =>
          simpa only [taylor_word, LinearMap.comp_apply, corestrict_word, map_zero] using
            long a b w

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
  (S : ShiftRows D E T)

def selectedLHUnaryDifferentialRows21 : List (Letter S) → Letters k (Letter S)
  | [a] => -(raw S [a])
  | _ => 0

def selectedLHBarB121 : Words k (Letter S) →ₗ[k] Words k (Letter S) :=
  insertionBar (g S) (selectedLHUnaryDifferentialRows21 S)

theorem selectedLHBarB1_core21 :
    corestrict.comp (selectedLHBarB121 S) =
      (unary (selectedLHUnaryDifferentialRows21 S)).comp corestrict := by
  rw [selectedLHBarB121, BarNormalizedDefect.corestrict_insertion]
  exact selectedUnaryTaylor_core21 _ (fun _ _ _ => rfl)

theorem selectedLHUnaryDifferential_raw21 (i j : Slot.{0}) (n : ℤ)
    (x : (Ch S i j).X n) :
    unary (selectedLHUnaryDifferentialRows21 S) (encode S i j n x) =
      -encode S i j (n+1) ((Ch S i j).d n x) := by
  have eq : unary (selectedLHUnaryDifferentialRows21 S) = -(unary (raw S)) := by
    apply HHBarMap.ext_letter
    intro a
    simp only [LinearMap.neg_apply, unary_single, selectedLHUnaryDifferentialRows21]
  rw [eq, LinearMap.neg_apply, differential]

#print axioms selectedUnaryTaylor_core21
#print axioms selectedLHBarB1_core21
#print axioms selectedLHUnaryDifferential_raw21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
