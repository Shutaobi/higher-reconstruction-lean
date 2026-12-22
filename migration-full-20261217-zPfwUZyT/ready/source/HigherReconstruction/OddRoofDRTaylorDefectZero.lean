import HigherReconstruction.OddRoofDRTaylorDefectCore

/-! The zero-output boundary of the actual relative Taylor identity: the
target unary sum and binary sum are empty, and positive input cannot be
partitioned into zero nonempty blocks. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorDefect
open TargetAction DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000
set_option maxSynthPendingDepth 12
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W) (o : Weight.Labels I)
local notation "A" => Mixed.Grade k I W 1
local notation "D" => TargetAction.Degree P W
local notation "J" => SourcePair.SourceFixed k I W
local notation "F" => TaylorCanonicalCut.F T

theorem target_unary_empty : TargetInvariant.unaryFixed P W 0 = 0 := by
  have hu : TargetUnary.targetUnary P W 0 = 0 := by
    apply TargetAction.tensor_ext D
    intro d x
    rw [TargetUnary.target_at_pure]
    simp
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rw [TargetInvariant.unaryFixed_read,hu]
  rfl

theorem target_binary_empty : TargetInvariant.binaryFixed P W 0 = 0 := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rw [TargetInvariant.binaryFixed_read,TargetCoBinary.binary_zero]
  rfl

theorem F_no_zero_blocks (n : ℕ) (hn : 0 < n) : F n 0 = 0 := by
  have ha : Mixed.assemble T (fun _ : Fin n => 1) (fun _ => le_rfl) 0 = 0 := by
    apply Mixed.mixed_ext
    intro d x
    rw [Mixed.assemble_at]
    letI : IsEmpty (Cut n 0) := ⟨fun c => (Nat.ne_of_gt hn) (by simpa using c.property.2.symm)⟩
    simp [component]
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rw [TaylorCanonicalCut.F_read,SourceQuotient.invariant_factorial,LinearMap.zero_apply]
  change ((n.factorial:k)⁻¹) •
    Mixed.assemble T (fun _ : Fin n => 1) (fun _ => le_rfl) 0 z.val = 0
  rw [ha,LinearMap.zero_apply,smul_zero]

theorem zero_output (n : ℕ) : TaylorActualCore.left T n 0 = right T o n 0 := by
  have hl : TaylorActualCore.left T n 0 = 0 := by
    rw [TaylorActualCore.left,target_unary_empty,target_binary_empty]
    simp
  rw [hl]
  symm
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      rw [right,SourcePair.asFixed,LinearMap.comp_zero]
    | succ n =>
      rw [right,F_no_zero_blocks T (n+1) (Nat.zero_lt_succ n)]
      simp

#print axioms zero_output
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorDefect
