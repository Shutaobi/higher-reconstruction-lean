import HigherReconstruction.OddRoofDRTargetInvariantBase
import HigherReconstruction.OddRoofDRTargetInvariantBlocks

/-! The actual adjacent coderivations restrict to the canonical
invariant tensor coalgebra. Small rank cases use the literal graded
flip; all larger ranks follow from checked deconcatenation. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant
open Finset DiscChart InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
set_option maxHeartbeats 870000
set_option synthInstance.maxHeartbeats 155000

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  (P : Palette k I) (W : ℕ)
local notation "T" => TargetAction.OutTensor (k:=k) P W
local notation "G₀" => TargetAction.Degree P W
local notation "J" => fixed (k:=k) G₀

theorem unary_fixed (m : ℕ) (z : J m) :
    TargetUnary.targetUnary P W m z.val ∈ J m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases (show m ≤ 1 ∨ m=2 ∨ 3 ≤ m by omega) with hm | hm | hm
    · exact fixed_small G₀ hm _
    · subst m
      exact unary_fixed_two P W z
    · obtain ⟨d,rfl⟩ : ∃ d, m=d+3 := ⟨m-3,by omega⟩
      apply fixed_extremes G₀ d
      · exact unary_block P W (l:=d+2) (r:=1) z (ih (d+2) (by omega)) (ih 1 (by omega))
      · let e : d+3=1+(d+2) := by omega
        let z' : J (1+(d+2)) := ⟨relocate G₀ e z.val,relocate_fixed G₀ e _ z.property⟩
        rw [unary_relocate P W e]
        exact unary_block P W (l:=1) (r:=d+2) z' (ih 1 (by omega)) (ih (d+2) (by omega))

theorem binary_fixed (m : ℕ) (z : J (m+1)) :
    TargetCoBinary.binary P W m z.val ∈ J m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases (show m ≤ 1 ∨ m=2 ∨ 3 ≤ m by omega) with hm | hm | hm
    · exact fixed_small G₀ hm _
    · subst m
      exact binary_fixed_three P W z
    · obtain ⟨d,rfl⟩ : ∃ d, m=d+3 := ⟨m-3,by omega⟩
      apply fixed_extremes G₀ d
      · exact binary_block P W (l:=d+2) (r:=1) z (ih (d+2) (by omega)) (ih 1 (by omega))
      · let e : d+3=1+(d+2) := by omega
        let e' : d+3+1=1+(d+2)+1 := congrArg (·+1) e
        let z' : J (1+(d+2)+1) := ⟨relocate G₀ e' z.val,relocate_fixed G₀ e' _ z.property⟩
        rw [binary_relocate P W e]
        exact binary_block P W (l:=1) (r:=d+2) z' (ih 1 (by omega)) (ih (d+2) (by omega))

def unaryFixed (m : ℕ) : J m →ₗ[k] J m :=
  ((TargetUnary.targetUnary P W m).comp (J m).subtype).codRestrict _ (unary_fixed P W m)

def binaryFixed (m : ℕ) : J (m+1) →ₗ[k] J m :=
  ((TargetCoBinary.binary P W m).comp (J (m+1)).subtype).codRestrict _ (binary_fixed P W m)

theorem unaryFixed_read {m : ℕ} (z : J m) :
    (unaryFixed P W m z).val = TargetUnary.targetUnary P W m z.val := rfl

theorem binaryFixed_read {m : ℕ} (z : J (m+1)) :
    (binaryFixed P W m z).val = TargetCoBinary.binary P W m z.val := rfl

#print axioms unary_fixed
#print axioms binary_fixed
#print axioms unaryFixed
#print axioms binaryFixed
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant

