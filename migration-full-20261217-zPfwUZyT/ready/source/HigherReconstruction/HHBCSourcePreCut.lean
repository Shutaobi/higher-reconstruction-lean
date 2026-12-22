import HigherReconstruction.HHBCSourceInterior
import HigherReconstruction.HHBCSourceCalibration
/-! The source-binary cut after applying the actual fixed Taylor blocks.
The left and right branch lengths are respectively (l+1,r) and (l,r+1);
the right branch evaluates the parity-twisted left input. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open DiscChart SourceQuotient SourcePair
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W) (o : Weight.Labels I)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000
local notation "J" => SourceFixed k I W
local notation "F" => fromInvariant T 1 le_rfl

theorem source_pre_cut (l r a b : ℕ) (z : J ((l+r)+1)) :
    TensorProduct.map (F a) (F b) (fixedCut (asFixed o (l+r) z)) =
      TensorProduct.map ((F a).comp (asFixed o l)) (F b) (inputLeftFixed l r z) +
      TensorProduct.map ((F a).comp (parityFixed l)) ((F b).comp (asFixed o r))
        (inputRightFixed l r z) := by
  have h := congrArg (TensorProduct.map
    (fromInvariant (n:=l) T 1 le_rfl a) (fromInvariant (n:=r) T 1 le_rfl b))
    (fixed_binary_deconcat (l:=l) (r:=r) o z)
  rw [map_add] at h
  have eL := TensorProduct.map_map (fromInvariant (n:=l) T 1 le_rfl a)
    (fromInvariant (n:=r) T 1 le_rfl b) (asFixed o l) (LinearMap.id : J r →ₗ[k] J r)
    (inputLeftFixed l r z)
  have eR := TensorProduct.map_map (fromInvariant (n:=l) T 1 le_rfl a)
    (fromInvariant (n:=r) T 1 le_rfl b) (parityFixed l) (asFixed o r)
    (inputRightFixed l r z)
  rw [LinearMap.comp_id] at eL
  exact h.trans (congrArg₂ (· + ·) eL eR)

theorem source_pre_cut_empty (a b : ℕ) (z : J 1) :
    TensorProduct.map (fromInvariant (n:=0) T 1 le_rfl a)
      (fromInvariant (n:=0) T 1 le_rfl b) (fixedCut (asFixed o 0 z)) = 0 := by
  rw [fixed_at_one_zero,LinearMap.zero_apply,map_zero,map_zero]

#print axioms source_pre_cut
#print axioms source_pre_cut_empty
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
end
