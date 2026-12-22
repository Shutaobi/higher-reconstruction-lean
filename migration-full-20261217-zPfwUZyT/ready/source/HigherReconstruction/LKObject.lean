import HigherReconstruction.LKBinary
import HigherReconstruction.DiagonalSelectedShiftedUnitRows

/-! Incidence, minimality and strict vanishing beyond arity two suffice
for a given projection. Both binary unit actions are derived, not supplied. -/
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

structure Shape : Prop where
  minimal : ContactDescent.Small.Minimal S.labels.degree M
  typed : ∀ {w i j}, S.matrixIncidence.Path i j w → ∀ a ∈ (M w).support,
    S.matrixIncidence.source a = i ∧ S.matrixIncidence.target a = j
  off : ∀ w, (¬ ∃ i j, S.matrixIncidence.Path i j w) → M w = 0
  vanish : ∀ w, (∃ i, S.unitLabel i ∈ w) → w.length ≠ 2 → M w = 0

variable {S M}

theorem Projection.objectwise (F : Projection S M) (hm : Shape S M) :
    Objectwise S.matrixIncidence S.labels.degree S.unitLabel M :=
  S.strict_objectwise M hm.minimal (F.binary hm.minimal) hm.typed hm.off hm.vanish

theorem Projection.shift_and_units (F : Projection S M) (hm : Shape S M) (i : Slot.{u}) :
    (S.shiftRow i).Valid S.matrixIncidence S.labels.degree (orig i) i i.2.down
      (negBit (i.2.down-1)) (negBit (-i.2.down-1)) M ∧
    (S.shiftRow i).unitSource = Finsupp.single (S.unitLabel (orig i)) 1 ∧
    (S.shiftRow i).unitTarget = Finsupp.single (S.unitLabel i) 1 :=
  ⟨F.shift hm.minimal i,S.shift_units i⟩

#print axioms Shape
#print axioms Projection.objectwise
#print axioms Projection.shift_and_units
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
