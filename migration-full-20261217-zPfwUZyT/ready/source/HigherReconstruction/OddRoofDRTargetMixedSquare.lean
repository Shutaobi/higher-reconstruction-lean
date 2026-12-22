import HigherReconstruction.OddRoofDRTargetFixedCut
import HigherReconstruction.OddRoofDRTargetUnaryRead
import HigherReconstruction.OddRoofDRSelected

/-! Exact arity-two mixed core of the square on the canonical target.
The binary map is the checked adjacent half-bracket, and its two unary
sides are the actual normalized Hochschild differential. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant
open Finset DiscChart InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 145000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  (P : Palette k I) (W : ℕ)
local notation "G₀" => TargetAction.Degree P W
local notation "O₀" => TargetAction.OutTensor (k:=k) P W
local notation "A₀" => Out P W
local notation "J" => fixed (k:=k) G₀
local notation "L₀" => Packet P W

def packetOne (v : L₀) : O₀ 1 :=
  PiTensorProduct.tprod k (fun _ : Fin 1 => packLetter P W v)

theorem binary_packet_one (u v : L₀) :
    TargetCoBinary.binary P W 1 (packetPair P W u v) =
      (2:k)⁻¹ • packetOne P W (bracketPacket P W u v) := by
  rw [packetPair_pure,TargetCoBinary.binary_at,Fin.sum_univ_one]
  have hs : TargetUnary.sign k (fun i => (tuple P W u v i).1) ((0:Fin 1).castSucc) = 1 := by
    simp [TargetUnary.sign,Weight.χ]
  rw [hs,one_smul]
  apply congrArg ((2:k)⁻¹ • ·)
  apply congrArg (PiTensorProduct.tprod k)
  funext i
  rw [Subsingleton.elim i 0,TargetCoBinary.siteWord,if_pos rfl]
  exact bracketPacket_read P W u v

theorem core_packetOne (u : L₀) :
    core (P:=P) (W:=W) (packetOne P W u) = u.2.val := by
  rw [packetOne,core,LinearMap.comp_apply,LinearEquiv.coe_coe,
    PiTensorProduct.subsingletonEquiv_apply_tprod,packLetter,TargetPair.letter,strip,
    DirectSum.toModule_lof,Submodule.subtype_apply]

theorem bracketPacket_value (u v : L₀) :
    (bracketPacket P W u v).2.val =
      Shift.Q P .even (u.1+1) (v.1+1) u.2.val v.2.val := by
  rw [Shift.value,add_sub_cancel_right]
  exact TargetPair.onGrade_at P W u.2 v.2

variable [CharZero k]

theorem packet_core_unary_binary (u v : L₀) :
    core (P:=P) (W:=W)
      (TargetUnary.targetUnary P W 1 (TargetCoBinary.binary P W 1 (packetPair P W u v)) +
        TargetCoBinary.binary P W 1 (TargetUnary.targetUnary P W 2 (packetPair P W u v))) = 0 := by
  have hUD (a : L₀) :
      core (P:=P) (W:=W) (TargetUnary.targetUnary P W 1 (packetOne P W a)) =
        dAt P .even (a.1+1) a.2.val := core_unary_single (P:=P) (W:=W) a.1 a.2
  simp only [map_add,unary_packet,map_smul,binary_packet_one,hUD,core_packetOne,
    bracketPacket_value]
  have hB : (bracketPacket P W u v).1+1=(u.1+1)+(v.1+1) := by
    change u.1+v.1+1+1=(u.1+1)+(v.1+1)
    omega
  change (2:k)⁻¹ • dAt P .even ((bracketPacket P W u v).1+1)
      (Shift.Q P .even (u.1+1) (v.1+1) u.2.val v.2.val) +
    ((2:k)⁻¹ • Shift.Q P .even (u.1+1+1) (v.1+1) (dAt P .even (u.1+1) u.2.val) v.2.val +
      Weight.χ k u.1 • ((2:k)⁻¹ • Shift.Q P .even (u.1+1) (v.1+1+1)
        u.2.val (dAt P .even (v.1+1) v.2.val))) = 0
  rw [hB,smul_comm (Weight.χ k u.1) ((2:k)⁻¹),← smul_add,← smul_add,← add_assoc]
  have e := Shift.unary_binary (P:=P) (j:=.even) (M:=(W:ℤ)) u.2.property v.2.property
  rw [add_sub_cancel_right] at e
  rw [e,smul_zero]

theorem ordered_core_unary_binary :
    (core (P:=P) (W:=W)).comp
      (((TargetUnary.targetUnary P W 1).comp (TargetCoBinary.binary P W 1)) +
       ((TargetCoBinary.binary P W 1).comp (TargetUnary.targetUnary P W 2))) = 0 := by
  refine TargetAction.tensor_ext (k:=k) (m:=2) G₀ ?_
  intro d x
  rw [pure_packet_two]
  exact packet_core_unary_binary P W _ _

theorem fixed_core_unary_binary (z : J 2) :
    core (P:=P) (W:=W)
      ((unaryFixed P W 1 (binaryFixed P W 1 z)).val +
        (binaryFixed P W 1 (unaryFixed P W 2 z)).val) = 0 := by
  simp only [unaryFixed_read,binaryFixed_read]
  exact LinearMap.congr_fun (ordered_core_unary_binary P W) z.val

#print axioms binary_packet_one
#print axioms bracketPacket_value
#print axioms ordered_core_unary_binary
#print axioms fixed_core_unary_binary
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant

