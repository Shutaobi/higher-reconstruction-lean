import HigherReconstruction.LUFeed
import HigherReconstruction.HHBarSmithProject

/-! The LH datum used here consists only of outputs at the actual
cohomology of the selected Hom complexes, the minimal and strict
word equations on actual composable nonempty inputs, and the actual
cohomology quotient at arity one. None of its fields assumes either
a tensor equation or any equations on broken strings. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5700
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

open Characteristic.Unfold BarNormalizedDefect

abbrev MixedRows := Feed S S.matrixIncidence S.labels.degree 1
abbrev ProjectRows := Feed S (inc S) (g S) 0

abbrev operation (m : MixedRows S) : Ops k S.labels.Label :=
  entries S S.matrixIncidence S.labels.degree 1 m

abbrev transferRows (f : ProjectRows S) : List (Letter S) → Letters k S.labels.Label :=
  entries S (inc S) (g S) 0 f

/-- The assertion taken from the strictly unital, objectwise transfer.
The projected identity is the Stasheff relation in this suspension. -/
structure Tagged where
  m : MixedRows S
  f : ProjectRows S
  zero : ∀ a i j (p : S.matrixIncidence.Path i j [a]) (ne), m [a] i j p ne = 0
  vanish : ∀ w, (∃ i, S.unitLabel i ∈ w) → w.length ≠ 2 →
    ∀ i j (p : S.matrixIncidence.Path i j w) (ne), m w i j p ne = 0
  square : ∀ ⦃i j w⦄, S.matrixIncidence.Path i j w → w ≠ [] →
    taylor (operation S m) (insertionBar S.labels.degree (operation S m) (word w)) = 0
  relation : Composable.Rows (inc S) (g S) (raw S) (operation S m) (transferRows S f)
  higher : ∀ w, (∃ i, one S i ∈ w) → 2 ≤ w.length →
    ∀ i j (p : (inc S).Path i j w) (ne), f w i j p ne = 0
  quotient : ∀ i j n (z : cycles (Ch S i j) n),
    unary (transferRows S f) (encode S i j n z.val) =
      S.row i j n (DiagonalClasses.cls (Ch S i j) n z)

namespace Tagged
variable {S} (A : Tagged S)
local notation "M" => operation S A.m
local notation "F" => transferRows S A.f

theorem full_square :
    (insertionBar S.labels.degree (M)).comp (insertionBar S.labels.degree (M)) = 0 := by
  have hm : Parity S.labels.degree S.labels.degree 1 (M) := by
    intro w i hi
    rw [entries_grade A.m w i hi]
  apply (Smith.square_relative hm).detect rfl rfl
  rw [← LinearMap.comp_assoc,corestrict_insertion]
  apply HHBarMap.ext_word
  intro w
  rw [LinearMap.comp_apply,LinearMap.zero_apply]
  by_cases e : w = []
  · subst w
    rw [insertionBar_word]
    simp [insertionSites,splits]
  by_cases c : ∃ i j, S.matrixIncidence.Path i j w
  · obtain ⟨i,j,p⟩ := c
    exact A.square p e
  · exact Composable.off_second (entries_typed A.m)
      (entries_off A.m) (entries_off A.m) S.labels.degree c

theorem shape : Shape S (M) where
  minimal := {
    empty := entries_empty A.m
    unary := fun a => entries_zero A.m [a] (A.zero a)
    grade := entries_grade A.m
    square := fun w => LinearMap.congr_fun A.full_square (word w) }
  typed := by intro w i j p x e; exact entries_typed A.m p x e
  off := entries_off A.m
  vanish w a l := entries_zero A.m w (A.vanish w a l)

theorem strict (i : Slot.{0}) : HHBarMap.Strict (one S i) (S.unitLabel i) (F) := by
  constructor
  · have z := A.quotient i i 0 ⟨D.dg.id (S.labels.obj i),D.dg.closed (S.labels.obj i)⟩
    change unary (F) (encode S i i 0 (D.dg.id (S.labels.obj i))) =
      S.row i i 0 (D.dg.ident (S.labels.obj i)) at z
    rw [one_at,unary_single,S.unit_at] at z
    exact z
  · intro w h l
    exact entries_zero A.f w (A.higher w ⟨i,h⟩ l)

theorem grade : HHBarMap.Graded (g S) S.labels.degree (F) := by
  intro w _ a h
  simpa using entries_grade A.f w a h

def projection : Projection S (M) where
  f := (F)
  empty := entries_empty A.f
  chain := Composable.on_words (raw_incident S) (raw_off S) (entries_typed A.f)
    (entries_off A.f) (entries_off A.m) A.grade A.relation
  graded := A.grade
  strict := A.strict
  typed := by intro w i j p x e; exact entries_typed A.f p x e
  off := entries_off A.f
  read := A.quotient

theorem selected_value {w : List (Letter S)} {i j : Slot.{0}}
    (p : (inc S).Path i j w) (ne : w ≠ []) :
    A.projection.f w = S.row i j (degree (g S) w + 0 + 1) (A.f w i j p ne) :=
  entries_on A.f p ne

#print axioms full_square
#print axioms shape
#print axioms strict
#print axioms projection
#print axioms selected_value
end Tagged
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
