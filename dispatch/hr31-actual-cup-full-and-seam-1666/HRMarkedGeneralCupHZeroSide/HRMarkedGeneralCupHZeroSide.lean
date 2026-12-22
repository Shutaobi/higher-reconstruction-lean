import HigherReconstruction.HRMarkedGeneralCupHZeroModel
import HigherReconstruction.HRMarkedOriginalGraphCupConstructed
import HigherReconstruction.DiagonalSignedLift

/-!
# The existing signed side reads the actual degree-zero cup

Given the original one-object graded class model, its already
constructed linear side map is multiplicative on degree-zero
classes. This does not construct that graded class model for the
arbitrary original P₀ input or extend the side to global cochains.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed.Graded
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension
open PointRecovery.Morita PointRecovery.Morita.Table Table.Walk Hoch
open NativeCup
universe u v z
variable {k : Type u} [Field k] {A : Type v} {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
  {P : Hoch.Model.{u,max u v,0,z} (Table.single U)} (G : Graded P)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6600

theorem audit_side_hzero_reads_original_class
    (c : Walk.Cycle (Table.single U) 0) :
    side N G (-1) (P.cls c) = auditNativeClassOfWalk N c := by
  unfold auditNativeClassOfWalk
  rw [← G.zero c,side_cls N G]

theorem audit_side_preserves_original_hzero_cup (x y : P.groups.X (-1)) :
    side N G (-1) (P.auditHZeroCup x y) =
      auditNativeHZeroCup D (side N G (-1) x) (side N G (-1) y) := by
  obtain ⟨c,rfl⟩ := P.onto x
  obtain ⟨d,rfl⟩ := P.onto y
  rw [P.audit_hzero_model_cup_mk c d,
    audit_side_hzero_reads_original_class N G (auditGeneralWalkCupCycle c d),
    audit_side_hzero_reads_original_class N G c,
    audit_side_hzero_reads_original_class N G d]
  exact audit_witnessed_native_hzero_cup N (audit_general_cycle_cup_has_witness c d)

#print axioms audit_side_hzero_reads_original_class
#print axioms audit_side_preserves_original_hzero_cup
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed.Graded
end
