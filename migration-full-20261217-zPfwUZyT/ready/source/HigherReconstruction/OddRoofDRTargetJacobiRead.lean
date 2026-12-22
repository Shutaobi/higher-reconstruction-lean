import HigherReconstruction.OddRoofDRTargetMixedSquare

/-! The actual normalized target two successive bracket insertions on
one ordered triple, with one unshuffle and the V51 outer half bracket,
read as the literal shifted Jacobi equation. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant
open Finset DiscChart Grid.Sym
open Grid.Sym.Power.Slice (Cuts)
open Grid.Sym.Power.Slice.Bar.Square (ab ac bc sum_three)
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 670000
set_option synthInstance.maxHeartbeats 140000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)
local notation "G₀" => TargetAction.Degree P W
local notation "O₀" => TargetAction.OutTensor (k:=k) P W
local notation "L₀" => Packet P W

def jacobiOuter : O₀ 2 →ₗ[k] Arrays P :=
  (core (P:=P) (W:=W)).comp (TargetCoBinary.binary P W 1)

def jacobiFront : O₀ 3 →ₗ[k] Arrays P :=
  (jacobiOuter P W).comp (TargetCoBinary.atFront P W 1)

def jacobiValue (u v w : L₀) : Arrays P :=
  Shift.Q P .even ((u.1+1)+(v.1+1)) (w.1+1)
    (Shift.Q P .even (u.1+1) (v.1+1) u.2.val v.2.val) w.2.val

theorem jacobiOuter_packet (u v : L₀) :
    jacobiOuter P W (packetPair P W u v) =
      (2:k)⁻¹ • Shift.Q P .even (u.1+1) (v.1+1) u.2.val v.2.val := by
  rw [jacobiOuter,LinearMap.comp_apply,binary_packet_one,map_smul,core_packetOne,bracketPacket_value]

theorem jacobiOuter_swap :
    (jacobiOuter P W).comp (TargetAction.act G₀ swapTwo) = jacobiOuter P W := by
  refine TargetAction.tensor_ext (k:=k) (m:=2) G₀ ?_
  intro d x
  let u := packetOf P W d x 0
  let v := packetOf P W d x 1
  have e : TargetAction.pure G₀ d x = packetPair P W u v := pure_packet_two P W d x
  rw [e,LinearMap.comp_apply,swap_packet,map_smul,jacobiOuter_packet,jacobiOuter_packet]
  have h := (Shift.symmetric P .even) (u.1+1) (v.1+1) u.2.val v.2.val
  simp only [add_sub_cancel_right] at h
  rw [smul_comm (Weight.χ k (u.1*v.1)) ((2:k)⁻¹),← h]

theorem jacobiFront_at (d : Fin 3 → ℤ) (x : ∀ i, G₀ (d i)) :
    jacobiFront P W (TargetAction.pure G₀ d x) =
      (2:k)⁻¹ • jacobiValue P W (packetOf P W d x 0) (packetOf P W d x 1)
        (packetOf P W d x 2) := by
  rw [jacobiFront,LinearMap.comp_apply,front_three,jacobiOuter_packet,bracketPacket_value]
  let u := packetOf P W d x 0
  let v := packetOf P W d x 1
  let w := packetOf P W d x 2
  have h : (bracketPacket P W u v).1+1 = (u.1+1)+(v.1+1) := by
    change u.1+v.1+1+1 = (u.1+1)+(v.1+1)
    omega
  change (2:k)⁻¹ • Shift.Q P .even ((bracketPacket P W u v).1+1) (w.1+1)
    (Shift.Q P .even (u.1+1) (v.1+1) u.2.val v.2.val) w.2.val =
      (2:k)⁻¹ • jacobiValue P W u v w
  rw [h,jacobiValue]

theorem jacobiFront_act (ρ : Equiv.Perm (Fin 3)) (d : Fin 3 → ℤ) (x : ∀ i, G₀ (d i)) :
    jacobiFront P W (TargetAction.act G₀ ρ (TargetAction.pure G₀ d x)) =
      Weight.χ k (inversions d ρ) • ((2:k)⁻¹ •
        jacobiValue P W (packetOf P W d x (ρ 0)) (packetOf P W d x (ρ 1))
          (packetOf P W d x (ρ 2))) := by
  have e := congrArg (jacobiFront P W) (TargetAction.act_at G₀ ρ d x)
  rw [map_smul,jacobiFront_at] at e
  exact e

theorem jacobiOuter_pair (τ : Cuts 2 1) (z : O₀ 3) :
    jacobiOuter P W (TargetPair.pair P W 1 τ z) =
      jacobiFront P W (TargetAction.act G₀ τ.val z) := rfl

private theorem ab_zero : ab.val 0 = 0 := rfl
private theorem ab_one : ab.val 1 = 1 := rfl
private theorem ab_two : ab.val 2 = 2 := rfl
private theorem ac_zero : ac.val 0 = 0 := by decide
private theorem ac_one : ac.val 1 = 2 := by decide
private theorem ac_two : ac.val 2 = 1 := by decide
private theorem bc_zero : bc.val 0 = 1 := by decide
private theorem bc_one : bc.val 1 = 2 := by decide
private theorem bc_two : bc.val 2 = 0 := by decide

private theorem ab_phase (d : Fin 3 → ℤ) : inversions d ab.val = 0 := by
  exact inversions_id d

private theorem ac_phase (d : Fin 3 → ℤ) : inversions d ac.val = d 1*d 2 := by
  simp only [inversions,Fin.sum_univ_three,tick,ac_zero,ac_one,ac_two]
  norm_num [Fin.lt_def,mul_comm]

private theorem bc_phase (d : Fin 3 → ℤ) : inversions d bc.val = d 0*(d 1+d 2) :=
  rotateThree_inversions d

variable [CharZero k]

theorem jacobiValue_zero (u v w : L₀) :
    jacobiValue P W u v w + Weight.χ k (v.1*w.1) • jacobiValue P W u w v +
      (Weight.χ k (u.1*v.1) * Weight.χ k (u.1*w.1)) • jacobiValue P W v w u = 0 := by
  simpa only [jacobiValue,add_sub_cancel_right] using
    (Shift.three (P:=P) (j:=.even) (M:=(W:ℤ)) u.2.property v.2.property w.2.property)

theorem jacobi_unshuffle_core : (jacobiOuter P W).comp (TargetPair.Q₂ P W 1) = 0 := by
  refine TargetAction.tensor_ext (k:=k) (m:=3) G₀ ?_
  intro d x
  rw [LinearMap.comp_apply,LinearMap.zero_apply,TargetPair.Q₂,LinearMap.sum_apply,map_sum,sum_three]
  have e (τ : Cuts 2 1) := (jacobiOuter_pair P W τ (TargetAction.pure G₀ d x)).trans
    (jacobiFront_act P W τ.val d x)
  rw [e ab,e ac,e bc,ab_phase,ac_phase,bc_phase,ab_zero,ab_one,ab_two,
    ac_zero,ac_one,ac_two,bc_zero,bc_one,bc_two]
  rw [show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul]
  have e : Weight.χ k (d 0*(d 1+d 2)) =
      Weight.χ k (d 0*d 1)*Weight.χ k (d 0*d 2) := by
    rw [mul_add,Weight.sign_sum]
  rw [e,smul_comm (Weight.χ k (d 1*d 2)) ((2:k)⁻¹),
    smul_comm (Weight.χ k (d 0*d 1)*Weight.χ k (d 0*d 2)) ((2:k)⁻¹),
    ← smul_add,← smul_add]
  have j := jacobiValue_zero P W (packetOf P W d x 0) (packetOf P W d x 1) (packetOf P W d x 2)
  change jacobiValue P W (packetOf P W d x 0) (packetOf P W d x 1) (packetOf P W d x 2) +
    Weight.χ k (d 1*d 2) • jacobiValue P W (packetOf P W d x 0) (packetOf P W d x 2) (packetOf P W d x 1)
    + (Weight.χ k (d 0*d 1)*Weight.χ k (d 0*d 2)) •
      jacobiValue P W (packetOf P W d x 1) (packetOf P W d x 2) (packetOf P W d x 0) = 0 at j
  rw [j,smul_zero]

#print axioms jacobiOuter_swap
#print axioms jacobiFront_act
#print axioms jacobiValue_zero
#print axioms jacobi_unshuffle_core
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant

