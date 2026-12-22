import HigherReconstruction.OddRoofDRTargetDegreeSites
import HigherReconstruction.OddRoofDRCoreInjective

/-! Exact parity laws on the actual ordered and fixed target carriers,
and the remaining original low-length unary square checks. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant
open Finset DiscChart InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 670000
set_option synthInstance.maxHeartbeats 150000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)
local notation "G₀" => TargetAction.Degree P W
local notation "O₀" => TargetAction.OutTensor (k:=k) P W
local notation "L₀" => Packet P W
local notation "J" => fixed (k:=k) G₀

theorem parity_square_ordered (m : ℕ) :
    (TargetCoUnary.parity (k:=k) G₀ m).comp (TargetCoUnary.parity (k:=k) G₀ m) = (LinearMap.id : O₀ m →ₗ[k] O₀ m) := by
  refine TargetAction.tensor_ext (k:=k) (m:=m) G₀ ?_
  intro d x
  rw [LinearMap.comp_apply,TargetCoUnary.parity_at,map_smul,TargetCoUnary.parity_at,
    smul_smul,Weight.sign_square,one_smul,LinearMap.id_apply]

theorem binary_parity_anti_ordered (m : ℕ) :
    (TargetCoUnary.parity (k:=k) G₀ m).comp (TargetCoBinary.binary P W m) =
      -((TargetCoBinary.binary P W m).comp (TargetCoUnary.parity (k:=k) G₀ (m+1))) := by
  refine TargetAction.tensor_ext (k:=k) (m:=m+1) G₀ ?_
  intro d x
  rw [pure_packetWord,LinearMap.comp_apply,LinearMap.neg_apply,LinearMap.comp_apply,
    parity_packetWord,map_smul,binary_packetWord,map_smul,map_sum]
  let a : k := Weight.χ k (∑ j, (packetOf P W d x j).1)
  let y : O₀ m := ∑ i : Fin m,
    TargetUnary.sign k (fun j => (packetOf P W d x j).1) i.castSucc •
      packetWord P W (contractWord P W (packetOf P W d x) i)
  change _ = -(a • ((2:k)⁻¹ • y))
  have e : -(a • ((2:k)⁻¹ • y)) = (2:k)⁻¹ • ((-a) • y) :=
    (neg_smul a ((2:k)⁻¹ • y)).symm.trans (smul_comm (-a) ((2:k)⁻¹) y)
  rw [e]
  apply congrArg ((2:k)⁻¹ • ·)
  unfold y
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,parity_packetWord,contractWord_grade,Weight.sign_step,smul_comm]

variable [CharZero k]

theorem unary_parity_anti_ordered (m : ℕ) :
    (TargetCoUnary.parity (k:=k) G₀ m).comp (TargetUnary.targetUnary P W m) =
      -((TargetUnary.targetUnary P W m).comp (TargetCoUnary.parity (k:=k) G₀ m)) := by
  refine TargetAction.tensor_ext (k:=k) (m:=m) G₀ ?_
  intro d x
  rw [pure_packetWord,LinearMap.comp_apply,LinearMap.neg_apply,LinearMap.comp_apply,
    parity_packetWord,map_smul,unary_packetWord,map_sum]
  let a : k := Weight.χ k (∑ j, (packetOf P W d x j).1)
  let y : O₀ m := ∑ i : Fin m,
    TargetUnary.sign k (fun j => (packetOf P W d x j).1) i •
      packetWord P W (raiseWord P W (packetOf P W d x) i)
  change _ = -(a • y)
  rw [← neg_smul a y]
  unfold y
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,parity_packetWord,raiseWord_grade,Weight.sign_step,smul_comm]

omit [CharZero k] in
theorem parity_square_fixed (m : ℕ) :
    (parityFixed (k:=k) G₀ m).comp (parityFixed (k:=k) G₀ m) = (LinearMap.id : J m →ₗ[k] J m) := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change TargetCoUnary.parity (k:=k) G₀ m (TargetCoUnary.parity (k:=k) G₀ m z.val) = z.val
  exact LinearMap.congr_fun (parity_square_ordered P W m) z.val

theorem binary_parity_anti_fixed (m : ℕ) :
    (parityFixed (k:=k) G₀ m).comp (binaryFixed P W m) =
      (-1:k) • ((binaryFixed P W m).comp (parityFixed (k:=k) G₀ (m+1))) := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change TargetCoUnary.parity (k:=k) G₀ m (TargetCoBinary.binary P W m z.val) =
    (-1:k) • (TargetCoBinary.binary P W m (TargetCoUnary.parity (k:=k) G₀ (m+1) z.val))
  exact (LinearMap.congr_fun (binary_parity_anti_ordered P W m) z.val).trans
    (neg_one_smul k (TargetCoBinary.binary P W m
      (TargetCoUnary.parity (k:=k) G₀ (m+1) z.val))).symm

theorem unary_parity_anti_fixed (m : ℕ) :
    (parityFixed (k:=k) G₀ m).comp (unaryFixed P W m) =
      (-1:k) • ((unaryFixed P W m).comp (parityFixed (k:=k) G₀ m)) := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change TargetCoUnary.parity (k:=k) G₀ m (TargetUnary.targetUnary P W m z.val) =
    (-1:k) • (TargetUnary.targetUnary P W m (TargetCoUnary.parity (k:=k) G₀ m z.val))
  exact (LinearMap.congr_fun (unary_parity_anti_ordered P W m) z.val).trans
    (neg_one_smul k (TargetUnary.targetUnary P W m
      (TargetCoUnary.parity (k:=k) G₀ m z.val))).symm

theorem unaryFixed_zero_length : unaryFixed P W 0 = 0 := by
  have h : TargetUnary.targetUnary P W 0 = 0 := by
    refine TargetAction.tensor_ext (k:=k) (m:=0) G₀ ?_
    intro d x
    simp [TargetUnary.target_at_pure]
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change TargetUnary.targetUnary P W 0 z.val = (0:O₀ 0)
  rw [h,LinearMap.zero_apply]

theorem binaryFixed_zero_length : binaryFixed P W 0 = 0 := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change TargetCoBinary.binary P W 0 z.val = (0:O₀ 0)
  rw [TargetCoBinary.binary_zero,LinearMap.zero_apply]

theorem unary_packetOne (u : L₀) :
    TargetUnary.targetUnary P W 1 (packetOne P W u) =
      packetOne P W (derivativePacket P W u) := by
  apply core_injective P W
  rw [core_packetOne]
  exact core_unary_single (P:=P) (W:=W) u.1 u.2

theorem unary_one_square_ordered :
    (TargetUnary.targetUnary P W 1).comp (TargetUnary.targetUnary P W 1) = 0 := by
  refine TargetAction.tensor_ext (k:=k) (m:=1) G₀ ?_
  intro d x
  let u := packetOf P W d x 0
  have e : TargetAction.pure G₀ d x = packetOne P W u := by
    apply congrArg (PiTensorProduct.tprod k)
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [e,LinearMap.comp_apply,unary_packetOne,unary_packetOne,LinearMap.zero_apply]
  apply core_injective P W
  rw [core_packetOne,map_zero]
  exact tail_square P u.2.property

theorem unary_fixed_one_square : (unaryFixed P W 1).comp (unaryFixed P W 1) = 0 := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change TargetUnary.targetUnary P W 1 (TargetUnary.targetUnary P W 1 z.val) = (0:O₀ 1)
  exact LinearMap.congr_fun (unary_one_square_ordered P W) z.val

#print axioms parity_square_fixed
#print axioms binary_parity_anti_fixed
#print axioms unary_parity_anti_fixed
#print axioms unaryFixed_zero_length
#print axioms binaryFixed_zero_length
#print axioms unary_fixed_one_square
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant

