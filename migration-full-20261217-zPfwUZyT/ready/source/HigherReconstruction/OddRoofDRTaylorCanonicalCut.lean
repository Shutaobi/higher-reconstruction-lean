import HigherReconstruction.OddRoofDRTaylorFixedSplit
import HigherReconstruction.OddRoofDRFixedRangeRead

/-! The actual Taylor map on signed invariants respects exact fixed-factor
deconcatenation. This transports the normalized ordered computation through
the canonical identification of the two fixed output carriers. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorCanonicalCut
open DiscChart TargetAction
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {P : Palette k I}
  {W : ℕ} (T : Series P W)
local notation "J" => SourcePair.SourceFixed k I W
local notation "D" => TargetAction.Degree P W
local notation "K" => InvariantCut.fixed (k:=k) D

def F (n m : ℕ) : J n →ₗ[k] K m :=
  (FixedRange.canonical m).toLinearMap.comp
    (SourceQuotient.fromInvariant T 1 (by norm_num) m)

def cut (n : ℕ) (a : Fin (n+1)) :
    J n →ₗ[k] (J a.val ⊗[k] J (n-a.val)) :=
  (SourcePair.fixedCut).comp
    (TargetInvariant.relocateFixed (Mixed.Grade k I W 1)
      (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)).symm)

omit [CharZero k] [Fintype I] in
theorem cut_read (n : ℕ) (a : Fin (n+1)) (x : J n) :
    cut (k:=k) (I:=I) (W:=W) n a x =
      SourcePair.fixedCut (TaylorFixedSplit.castFixed
        (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)) x) := by
  change SourcePair.fixedCut
    (TargetInvariant.relocateFixed (Mixed.Grade k I W 1)
      (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)).symm x) = _
  congr 1
  apply Subtype.ext
  rw [TargetInvariant.relocateFixed_read,TaylorFixedSplit.castFixed_read]
  rfl

theorem F_read (n m : ℕ) (x : J n) :
    (F T n m x).val = (SourceQuotient.fromInvariant T 1 (by norm_num) m x).val := rfl

theorem deconcat (n l r : ℕ) (x : J n) :
    InvariantCut.fixedCut D (F T n (l+r) x) =
      ∑ a : Fin (n+1), TensorProduct.map (F T a.val l) (F T (n-a.val) r)
        (cut (k:=k) (I:=I) (W:=W) n a x) := by
  apply TargetInvariant.inclusion_pair_injective D l r
  rw [InvariantCut.fixedCut_read,F_read,map_sum]
  change OrderedSplit.out P W l r
    (SourceQuotient.fromInvariant T 1 (by norm_num) (l+r) x).val = _
  rw [TaylorFixedSplit.normalized_split_read]
  apply Finset.sum_congr rfl
  intro a _
  rw [cut_read]
  unfold TaylorFixedSplit.readFixedCut F
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rfl

#print axioms cut_read
#print axioms deconcat
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorCanonicalCut
