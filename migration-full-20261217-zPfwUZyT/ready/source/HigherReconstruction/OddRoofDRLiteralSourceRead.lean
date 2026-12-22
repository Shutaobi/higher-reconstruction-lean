import HigherReconstruction.OddRoofDRLiteralTaylorLift
import HigherReconstruction.HHBCSourceCanonicalSeam

/-! Match every transported placement in the actual source cut, including
the two distinct translated cuts for the binary co-Leibniz rule. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open DiscChart
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 130000

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {W : ℕ} (o : Weight.Labels I)
local notation "E₀" => sourceFamily k I W
local notation "B₀" => SourcePair.asFixed (k:=k) (W:=W) o
local notation "S₀" => SourcePair.parityFixed (k:=k) (I:=I) (W:=W)
local notation "C₀" => TaylorCanonicalCut.cut (k:=k) (I:=I) (W:=W)

def sourceFixedFamily (l r : ℕ) : E₀ (l+r) →ₗ[k] (E₀ l ⊗[k] E₀ r) :=
  SourcePair.fixedCut

local notation "D₀" => sourceFixedFamily (k:=k) (I:=I) (W:=W)
local notation "K₀" => IndexedTensor.inputCut (k:=k) E₀ D₀

omit [CharZero k] [Fintype I] in
theorem source_cut_cast {n l r : ℕ} (e : n=l+r) (z : E₀ n) :
    K₀ n l r z = SourcePair.fixedCut (SourcePair.castJ e z) := by
  subst n
  exact IndexedTensor.inputCut_exact E₀ D₀ l r z

omit [CharZero k] [Fintype I] in
theorem source_placed (n : ℕ) (a : Fin (n+1)) :
    C₀ n a = K₀ n a.val (n-a.val) := by
  apply LinearMap.ext
  intro z
  rw [TaylorCanonicalCut.cut_read,source_cut_cast
    (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)).symm,castJ_head]

theorem source_local_read (l r : ℕ) (x : E₀ ((l+r)+1)) :
    D₀ l r (B₀ (l+r) x) =
      TensorProduct.map (B₀ l) (LinearMap.id : E₀ r →ₗ[k] E₀ r)
        (K₀ ((l+r)+1) (l+1) r x) +
      TensorProduct.map (S₀ l) (B₀ r) (K₀ ((l+r)+1) l (r+1) x) := by
  have hL : K₀ ((l+r)+1) (l+1) r x = SourcePair.inputLeftFixed l r x :=
    source_cut_cast (l:=l+1) (r:=r) (by omega) x
  have hR : K₀ ((l+r)+1) l (r+1) x = SourcePair.inputRightFixed l r x :=
    source_cut_cast (l:=l) (r:=r+1) (by omega) x
  rw [hL,hR]
  exact SourcePair.fixed_binary_deconcat o x

#print axioms source_cut_cast
#print axioms source_placed
#print axioms source_local_read
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
