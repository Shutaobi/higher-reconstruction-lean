import HigherReconstruction.LIPlus
import HigherReconstruction.HHBCCommonObjectwise

/-! The reverse map of one objectwise transfer on the actual selected
objects. No endomorphism restriction, comparison to Assemble, or second
transfer is included in this input. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap HHBarMap.DGSide
open HHPrimitive HHPrimitive.COS HHPrimitive.Anchor HHPrimitive.Anchor.Local
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical
universe u v
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T)

variable (M : Ops k S.labels.Label)

structure Projection where
  f : List (Letter S) → Letters k S.labels.Label
  empty : f [] = 0
  chain : CoalChain (g S) S.labels.degree (raw S) M f
  graded : HHBarMap.Graded (g S) S.labels.degree f
  strict : ∀ i, HHBarMap.Strict (one S i) (S.unitLabel i) f
  typed : ∀ {w i j}, (inc S).Path i j w → ∀ a ∈ (f w).support,
    S.matrixIncidence.source a = i ∧ S.matrixIncidence.target a = j
  off : ∀ w, (¬ ∃ i j, (inc S).Path i j w) → f w = 0
  read : ∀ i j n (z : cycles (Ch S i j) n),
    unary f (encode S i j n z.val) = S.row i j n (DiagonalClasses.cls (Ch S i j) n z)

namespace Projection
variable {S M} (F : Projection S M) (i : Slot.{u})

def cut := Corner.rows (inc S) S.matrixIncidence i F.f

theorem closed : Corner.Closed (inc S) S.matrixIncidence i F.f := by
  have p (w : List (Cut S i)) : (inc S).Path i i (w.map Subtype.val) := by
    induction w with
    | nil => exact Incidence.Path.nil i
    | cons a w ih => exact Incidence.Path.cons a.property.1 a.property.2 ih
  intro w x hx
  exact F.typed (p w) x hx

theorem cut_literal (w : List (Cut S i)) :
    Corner.letters S.matrixIncidence i (F.cut i w) = F.f (w.map Subtype.val) :=
  Corner.read (inc S) S.matrixIncidence i F.f (F.closed i) w

theorem cut_strict : HHBarMap.Strict (chart S i).u (S.unitCut i) (F.cut i) :=
  Corner.strict (inc S) S.matrixIncidence i F.f (F.closed i)
    (asUnit S i) (S.unitCut i) (F.strict i)

theorem cut_grade :
    HHBarMap.Graded (chart S i).w (S.labels.degree ∘ Subtype.val) (F.cut i) :=
  Corner.graded_restrict F.f F.graded

theorem cut_chain (obj : Objectwise S.matrixIncidence S.labels.degree S.unitLabel M) :
    (expand (F.cut i)).comp (insertionBar (chart S i).w (chart S i).plus) =
      (S.endFrame i M).d.comp (expand (F.cut i)) := by
  rw [plus_actual,chart_deg]
  apply ext_word
  exact Corner.chain (inc S) S.matrixIncidence i (g S) (raw S) (raw_closed S i)
    S.labels.degree M (obj.corner_closed i) F.f (F.closed i) F.chain

#print axioms Projection
#print axioms cut
#print axioms closed
#print axioms cut_literal
#print axioms cut_strict
#print axioms cut_grade
#print axioms cut_chain
end Projection
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
