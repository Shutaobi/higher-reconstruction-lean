import HigherReconstruction.OddRoofDRTargetInvariantPair
import HigherReconstruction.OddRoofDRInvariantExtremes

/-! Concrete fixedness bases: unary on two letters and binary from
three to two. Rotation expresses the second adjacent binary summand
as the graded flip of the first on a fixed triple. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant
open Finset DiscChart Grid.Sym Grid.Sym.Power.Slice
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)
local notation "A₀" => Out P W
local notation "O₀" => TargetAction.OutTensor (k:=k) P W
local notation "G₀" => TargetAction.Degree P W
local notation "J₀" => Packet P W

def packetOf {m : ℕ} (d : Fin m → ℤ) (x : ∀ i, G₀ (d i)) (i : Fin m) : J₀ := ⟨d i,x i⟩

theorem pure_packet_two (d : Fin 2 → ℤ) (x : ∀ i, G₀ (d i)) :
    TargetAction.pure G₀ d x = packetPair P W (packetOf P W d x 0) (packetOf P W d x 1) := by
  apply congrArg (PiTensorProduct.tprod k)
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rw [Subsingleton.elim j 0]
    rfl

def rotateThree : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

@[simp] theorem rotateThree_zero : rotateThree 0 = 1 := by decide
@[simp] theorem rotateThree_one : rotateThree 1 = 2 := by decide
@[simp] theorem rotateThree_two : rotateThree 2 = 0 := by decide

theorem rotateThree_inversions (d : Fin 3 → ℤ) :
    Grid.Sym.inversions d rotateThree = d 0*(d 1+d 2) := by
  simp only [Grid.Sym.inversions,Fin.sum_univ_three,Grid.Sym.tick,
    rotateThree_zero,rotateThree_one,rotateThree_two]
  norm_num [Fin.lt_def]
  ring

theorem front_three (d : Fin 3 → ℤ) (x : ∀ i, G₀ (d i)) :
    TargetCoBinary.atFront P W 1 (TargetAction.pure G₀ d x) =
      packetPair P W (bracketPacket P W (packetOf P W d x 0) (packetOf P W d x 1))
        (packetOf P W d x 2) := by
  rw [TargetAction.pure,TargetCoBinary.atFront_at]
  apply congrArg (PiTensorProduct.tprod k)
  funext i
  refine Fin.cases ?_ ?_ i
  · change Fin.append (fun _ : Fin 1 => _) _ (Fin.castAdd 1 (0:Fin 1)) = _
    rw [Fin.append_left]
    change TargetCoBinary.bracketLetter P W (packLetter P W (packetOf P W d x 0))
      (packLetter P W (packetOf P W d x 1)) = _
    exact bracketPacket_read P W (packetOf P W d x 0) (packetOf P W d x 1)
  · intro j
    rw [Subsingleton.elim j 0]
    change Fin.append (fun _ : Fin 1 => _) _ (Fin.natAdd 1 (0:Fin 1)) = _
    rw [Fin.append_right]
    rfl

theorem binary_three_pure (d : Fin 3 → ℤ) (x : ∀ i, G₀ (d i)) :
    TargetCoBinary.binary P W 2 (TargetAction.pure G₀ d x) =
      (2:k)⁻¹ • (packetPair P W (bracketPacket P W (packetOf P W d x 0) (packetOf P W d x 1))
          (packetOf P W d x 2) +
        Weight.χ k (d 0) • packetPair P W (packetOf P W d x 0)
          (bracketPacket P W (packetOf P W d x 1) (packetOf P W d x 2))) := by
  rw [TargetCoBinary.binary_at,Fin.sum_univ_two]
  have s0 : TargetUnary.sign k d ((0:Fin 2).castSucc) = 1 := by
    simp [TargetUnary.sign,Weight.χ]
  have s1 : TargetUnary.sign k d ((1:Fin 2).castSucc) = Weight.χ k (d 0) := by
    norm_num [TargetUnary.sign,Finset.sum_filter,Fin.sum_univ_three,Fin.lt_def]
  rw [s0,s1,one_smul]
  apply congrArg ((2:k)⁻¹ • ·)
  apply congrArg₂ (· + ·)
  · apply congrArg (PiTensorProduct.tprod k)
    funext i
    refine Fin.cases ?_ ?_ i
    · change TargetCoBinary.bracketLetter P W (packLetter P W (packetOf P W d x 0))
        (packLetter P W (packetOf P W d x 1)) = _
      exact bracketPacket_read P W _ _
    · intro j
      rw [Subsingleton.elim j 0]
      change TargetCoBinary.siteWord P W (TargetCoBinary.toLetter P W d x) 0 1 = _
      rw [TargetCoBinary.siteWord,if_neg (show (1:Fin 2) ≠ 0 by decide),
        TargetCoBinary.eraseRight_right (show (0:Fin 2) < 1 by decide)]
      rfl
  · apply congrArg (fun v => Weight.χ k (d 0) • PiTensorProduct.tprod k v)
    funext i
    refine Fin.cases ?_ ?_ i
    · change TargetCoBinary.siteWord P W (TargetCoBinary.toLetter P W d x) 1 0 = _
      rw [TargetCoBinary.siteWord,if_neg (show (0:Fin 2) ≠ 1 by decide),
        TargetCoBinary.eraseRight_left (show (0:Fin 2) ≤ 1 by decide)]
      rfl
    · intro j
      rw [Subsingleton.elim j 0]
      change TargetCoBinary.bracketLetter P W (packLetter P W (packetOf P W d x 1))
        (packLetter P W (packetOf P W d x 2)) = _
      exact bracketPacket_read P W _ _

theorem binary_three :
    TargetCoBinary.binary P W 2 =
      (2:k)⁻¹ • (TargetCoBinary.atFront P W 1 +
        (TargetAction.act G₀ swapTwo).comp
          ((TargetCoBinary.atFront P W 1).comp (TargetAction.act G₀ rotateThree))) := by
  refine TargetAction.tensor_ext (k:=k) (m:=3) G₀ (Z:=O₀ 2) ?_
  intro d x
  rw [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    binary_three_pure,front_three,TargetAction.act_at,rotateThree_inversions,map_smul,front_three,
    map_smul,swap_packet]
  have e (i : Fin 3) : packetOf P W (d ∘ rotateThree) (fun j => x (rotateThree j)) i =
      packetOf P W d x (rotateThree i) := rfl
  have e₀ := (e 0).trans (congrArg (packetOf P W d x) rotateThree_zero)
  have e₁ := (e 1).trans (congrArg (packetOf P W d x) rotateThree_one)
  have e₂ := (e 2).trans (congrArg (packetOf P W d x) rotateThree_two)
  rw [e₀,e₁,e₂]
  simp only [packetOf,bracketPacket,smul_smul]
  have h : Weight.χ k (d 0*(d 1+d 2)) * Weight.χ k ((d 1+d 2+1)*d 0) = Weight.χ k (d 0) := by
    rw [← Weight.sign_sum,show d 0*(d 1+d 2)+(d 1+d 2+1)*d 0 =
        d 0*(d 1+d 2)+d 0*(d 1+d 2)+d 0 by ring,Weight.sign_sum,
      Weight.sign_sum,Weight.sign_square,one_mul]
  rw [h]

theorem swap_involutive (z : O₀ 2) :
    TargetAction.act G₀ swapTwo (TargetAction.act G₀ swapTwo z) = z := by
  have h : swapTwo * swapTwo = 1 := Equiv.swap_swap _ _
  rw [← LinearMap.comp_apply,← TargetAction.act_mul,h,TargetAction.act_one,LinearMap.id_apply]

theorem swap_fixed_two (z : O₀ 2) (h : TargetAction.act G₀ swapTwo z = z) :
    z ∈ InvariantCut.fixed G₀ 2 := by
  apply InvariantCut.fixed_adjacent
  intro i j h'
  have hi : i = 0 := Fin.ext (by have := j.isLt; omega)
  have hj : j = 1 := Fin.ext (by rw [hi] at h'; exact h')
  rw [hi,hj]
  exact h

theorem binary_fixed_three (z : InvariantCut.fixed G₀ 3) :
    TargetCoBinary.binary P W 2 z.val ∈ InvariantCut.fixed G₀ 2 := by
  apply swap_fixed_two
  have e : TargetAction.act G₀ rotateThree z.val = z.val :=
    (Action.stable_iff (TargetAction.signed G₀ 3) z.val).mp z.property rotateThree
  rw [binary_three,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,e,map_smul,map_add,swap_involutive,add_comm]

variable [CharZero k]

theorem unary_swap :
    (TargetAction.act G₀ swapTwo).comp (TargetUnary.targetUnary P W 2) =
      (TargetUnary.targetUnary P W 2).comp (TargetAction.act G₀ swapTwo) := by
  refine TargetAction.tensor_ext (k:=k) (m:=2) G₀ (Z:=O₀ 2) ?_
  intro d x
  let u := packetOf P W d x 0
  let v := packetOf P W d x 1
  have e : TargetAction.pure G₀ d x = packetPair P W u v := pure_packet_two P W d x
  rw [e,LinearMap.comp_apply,LinearMap.comp_apply]
  simp only [unary_packet,swap_packet,map_add,map_smul,smul_add,smul_smul,derivativePacket]
  have h₁ : Weight.χ k ((u.1+1)*v.1) = Weight.χ k (u.1*v.1)*Weight.χ k v.1 := by
    rw [add_mul,one_mul,Weight.sign_sum]
  have h₂ : Weight.χ k u.1 * Weight.χ k (u.1*(v.1+1)) = Weight.χ k (u.1*v.1) := by
    rw [mul_add,mul_one,Weight.sign_sum,← mul_assoc,mul_comm (Weight.χ k u.1),mul_assoc,
      Weight.sign_square,mul_one]
  rw [h₁,h₂,add_comm]

theorem unary_fixed_two (z : InvariantCut.fixed G₀ 2) :
    TargetUnary.targetUnary P W 2 z.val ∈ InvariantCut.fixed G₀ 2 := by
  apply swap_fixed_two
  have e : TargetAction.act G₀ swapTwo z.val = z.val :=
    (Action.stable_iff (TargetAction.signed G₀ 2) z.val).mp z.property swapTwo
  rw [← LinearMap.comp_apply,unary_swap,LinearMap.comp_apply,e]

#print axioms binary_three
#print axioms binary_fixed_three
#print axioms unary_swap
#print axioms unary_fixed_two
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant

