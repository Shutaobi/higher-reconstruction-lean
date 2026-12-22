import HigherReconstruction.OddRoofDRTargetCoBinarySplit
import HigherReconstruction.OddRoofDRTargetCoUnary

/-! Exact two-letter graded flip, unary action, and the actual binary
head value on normalized Hochschild output tensors. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant
open Finset DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 610000
set_option synthInstance.maxHeartbeats 125000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  (P : Palette k I) (W : ℕ)
local notation "A₀" => Out P W
local notation "O₀" => TargetAction.OutTensor (k:=k) P W
local notation "G₀" => TargetAction.Degree P W

abbrev Packet (P : Palette k I) (W : ℕ) := Σ p : ℤ, TargetAction.Degree P W p
local notation "J₀" => Packet P W

def packLetter (u : J₀) : A₀ := TargetPair.letter P W 1 u.1 u.2

def tuple (u v : J₀) : Fin 2 → J₀ := Fin.cases u (fun _ => v)

def packetPair (u v : J₀) : O₀ 2 :=
  PiTensorProduct.tprod k (packLetter P W ∘ tuple P W u v)

theorem packetPair_pure (u v : J₀) :
    packetPair P W u v =
      TargetAction.pure G₀ (fun i => (tuple P W u v i).1) (fun i => (tuple P W u v i).2) := rfl

def swapTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

@[simp] theorem swapTwo_zero : swapTwo 0 = 1 := by decide
@[simp] theorem swapTwo_one : swapTwo 1 = 0 := by decide

theorem swapTwo_inversions (d : Fin 2 → ℤ) :
    Grid.Sym.inversions d swapTwo = d 0*d 1 := by
  simp only [Grid.Sym.inversions,Fin.sum_univ_two,Grid.Sym.tick,swapTwo_zero,swapTwo_one]
  norm_num [Fin.lt_def,mul_comm]

theorem swap_packet (u v : J₀) :
    TargetAction.act G₀ swapTwo (packetPair P W u v) =
      Weight.χ k (u.1*v.1) • packetPair P W v u := by
  rw [packetPair_pure,TargetAction.act_at,swapTwo_inversions,packetPair_pure]
  change Weight.χ k (u.1*v.1) • PiTensorProduct.tprod k
    (fun i => packLetter P W (tuple P W u v (swapTwo i))) = _
  apply congrArg (fun z => Weight.χ k (u.1*v.1) • PiTensorProduct.tprod k z)
  funext i
  refine Fin.cases ?_ ?_ i
  · rw [swapTwo_zero]
    rfl
  · intro j
    rw [Subsingleton.elim j 0]
    change packLetter P W (tuple P W u v (swapTwo 1)) = _
    rw [swapTwo_one]
    rfl

def bracketPacket (u v : J₀) : J₀ :=
  ⟨u.1+v.1+1,Submodule.inclusion (tail_mono P (show (1:ℤ) ≤ (1+1) by omega))
    (TargetPair.onGrade P W 1 1 u.1 v.1 u.2 v.2)⟩

theorem bracketPacket_read (u v : J₀) :
    TargetCoBinary.bracketLetter P W (packLetter P W u) (packLetter P W v) =
      packLetter P W (bracketPacket P W u v) := by
  rw [TargetCoBinary.bracketLetter,packLetter,packLetter,TargetPair.graded_at]
  change (TargetPair.weaken P W 2 1 (by omega))
    (TargetPair.letter P W 2 (u.1+v.1+1) (TargetPair.onGrade P W 1 1 u.1 v.1 u.2 v.2)) = _
  rw [TargetPair.weaken_at P W 2 1 (by omega) (u.1+v.1+1) (TargetPair.onGrade P W 1 1 u.1 v.1 u.2 v.2)]
  rfl

variable [CharZero k]
def derivativePacket (u : J₀) : J₀ :=
  ⟨u.1+1,TargetUnary.targetD P W u.1 u.2⟩

theorem unary_packet (u v : J₀) :
    TargetUnary.targetUnary P W 2 (packetPair P W u v) =
      packetPair P W (derivativePacket P W u) v +
        Weight.χ k u.1 • packetPair P W u (derivativePacket P W v) := by
  rw [packetPair_pure,TargetUnary.target_at_pure,Fin.sum_univ_two]
  have s0 : TargetUnary.sign k (fun i => (tuple P W u v i).1) (0:Fin 2) = 1 := by
    simp [TargetUnary.sign,Weight.χ]
  have s1 : TargetUnary.sign k (fun i => (tuple P W u v i).1) (1:Fin 2) = Weight.χ k u.1 := by
    simp only [TargetUnary.sign,Finset.sum_filter,Fin.sum_univ_two]
    have e : (0:Fin 2) < 1 := by decide
    simp [e,tuple]
  rw [s0,s1,one_smul]
  apply congrArg₂ (· + ·)
  · apply congrArg (PiTensorProduct.tprod k)
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rw [Subsingleton.elim j 0]
      rfl
  · apply congrArg (fun z => Weight.χ k u.1 • PiTensorProduct.tprod k z)
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rw [Subsingleton.elim j 0]
      rfl

#print axioms swapTwo_inversions
#print axioms swap_packet
#print axioms bracketPacket_read
#print axioms unary_packet
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant

