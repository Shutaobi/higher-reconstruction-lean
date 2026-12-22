import HigherReconstruction.OddRoofDRTargetJacobiRead
import HigherReconstruction.OddRoofDRCoreInjective

/-! On the actual fixed length-three target, the adjacent binary
coderivation squares to zero in length one. The unshuffle sum detects
the front contribution without imposing an ordered Jacobi identity. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant
open Finset DiscChart Grid.Sym
open Grid.Sym.Power.Slice (Cuts)
open Grid.Sym.Power.Slice.Bar.Square (ab)
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 130000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)
local notation "G₀" => TargetAction.Degree P W
local notation "O₀" => TargetAction.OutTensor (k:=k) P W
local notation "J" => InvariantCut.fixed (k:=k) G₀

theorem jacobi_unshuffle_fixed (z : J 3) :
    TargetPair.Q₂ P W 1 z.val =
      (Fintype.card (Cuts 2 1):k) • TargetCoBinary.atFront P W 1 z.val := by
  have act (τ : Cuts 2 1) : TargetAction.act G₀ τ.val z.val = z.val :=
    (Action.stable_iff (TargetAction.signed G₀ 3) z.val).mp z.property τ.val
  have read (τ : Cuts 2 1) : TargetPair.pair P W 1 τ z.val =
      TargetCoBinary.atFront P W 1 z.val := by
    change TargetCoBinary.atFront P W 1 (TargetAction.act G₀ τ.val z.val) = _
    rw [act]
  simp only [TargetPair.Q₂,LinearMap.sum_apply,read,sum_const,card_univ,Nat.cast_smul_eq_nsmul]

theorem jacobi_adjacent_fixed_read [CharZero k] (z : J 3) :
    jacobiOuter P W (TargetCoBinary.binary P W 2 z.val) = jacobiFront P W z.val := by
  have act : TargetAction.act G₀ rotateThree z.val = z.val :=
    (Action.stable_iff (TargetAction.signed G₀ 3) z.val).mp z.property rotateThree
  have swap (v : O₀ 2) : jacobiOuter P W (TargetAction.act G₀ swapTwo v) =
      jacobiOuter P W v := LinearMap.congr_fun (jacobiOuter_swap P W) v
  simp only [binary_three,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
    map_smul,map_add,act,swap,jacobiFront]
  rw [← two_smul k,inv_smul_smul₀ (show (2:k) ≠ 0 by norm_num)]

variable [CharZero k]

theorem jacobi_front_fixed_zero (z : J 3) :
    jacobiFront P W z.val = 0 := by
  have h := LinearMap.congr_fun (jacobi_unshuffle_core P W) z.val
  rw [LinearMap.comp_apply,LinearMap.zero_apply,jacobi_unshuffle_fixed,map_smul] at h
  letI : Nonempty (Cuts 2 1) := ⟨ab⟩
  have nz : (Fintype.card (Cuts 2 1):k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (smul_eq_zero.mp h).resolve_left nz

theorem fixed_core_binary_binary (z : J 3) :
    core (P:=P) (W:=W) (binaryFixed P W 1 (binaryFixed P W 2 z)).val = 0 := by
  simp only [binaryFixed_read]
  change jacobiOuter P W (TargetCoBinary.binary P W 2 z.val) = _
  rw [jacobi_adjacent_fixed_read, jacobi_front_fixed_zero]

theorem fixed_binary_binary :
    (binaryFixed P W 1).comp (binaryFixed P W 2) = 0 := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change (binaryFixed P W 1 (binaryFixed P W 2 z)).val = (0:O₀ 1)
  apply core_injective P W
  rw [map_zero]
  exact fixed_core_binary_binary P W z

#print axioms jacobi_unshuffle_fixed
#print axioms jacobi_front_fixed_zero
#print axioms fixed_core_binary_binary
#print axioms fixed_binary_binary
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant

