import HigherReconstruction.OddRoofDRTargetMixedSquare

/-! Literal homogeneous packet words for the target operations. At
either an actual unary site or an actual binary site, the shifted
total degree of the true output tensor is the input degree plus one. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant
open Finset DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 130000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)
local notation "G₀" => TargetAction.Degree P W
local notation "O₀" => TargetAction.OutTensor (k:=k) P W
local notation "L₀" => Packet P W

def packetWord {m : ℕ} (u : Fin m → L₀) : O₀ m :=
  PiTensorProduct.tprod k (fun j => packLetter P W (u j))

theorem pure_packetWord {m : ℕ} (d : Fin m → ℤ) (x : ∀ j, G₀ (d j)) :
    TargetAction.pure G₀ d x = packetWord P W (packetOf P W d x) := rfl

theorem parity_packetWord {m : ℕ} (u : Fin m → L₀) :
    TargetCoUnary.parity G₀ m (packetWord P W u) =
      Weight.χ k (∑ j, (u j).1) • packetWord P W u :=
  TargetCoUnary.parity_at G₀ (fun j => (u j).1) (fun j => (u j).2)

def contractWord {m : ℕ} (u : Fin (m+1) → L₀) (i j : Fin m) : L₀ :=
  if j=i then bracketPacket P W (u i.castSucc) (u i.succ)
  else u (TargetCoBinary.eraseRight i j)

theorem contractWord_grade_at {m : ℕ} (u : Fin (m+1) → L₀) (i j : Fin m) :
    (contractWord P W u i j).1 =
      (u (TargetCoBinary.eraseRight i j)).1 + (if j=i then (u i.succ).1+1 else 0) := by
  by_cases h : j=i
  · subst j
    rw [contractWord,if_pos rfl,if_pos rfl,TargetCoBinary.eraseRight_left (le_refl i)]
    change (u i.castSucc).1+(u i.succ).1+1 = (u i.castSucc).1+((u i.succ).1+1)
    exact add_assoc _ _ _
  · simp only [contractWord,if_neg h,add_zero]

theorem contractWord_grade {m : ℕ} (u : Fin (m+1) → L₀) (i : Fin m) :
    (∑ j, (contractWord P W u i j).1) = (∑ j, (u j).1)+1 := by
  simp only [contractWord_grade_at,sum_add_distrib]
  have hs : (∑ j : Fin m, if j=i then (u i.succ).1+1 else 0) = (u i.succ).1+1 := by simp
  have h := Fin.sum_univ_succAbove (fun j => (u j).1) i.succ
  change (∑ j : Fin (m+1), (u j).1) = (u i.succ).1 + ∑ j : Fin m, (u (TargetCoBinary.eraseRight i j)).1 at h
  rw [hs,h]
  abel

theorem pack_contractWord {m : ℕ} (u : Fin (m+1) → L₀) (i j : Fin m) :
    TargetCoBinary.siteWord P W (fun q => packLetter P W (u q)) i j =
      packLetter P W (contractWord P W u i j) := by
  by_cases h : j=i
  · simp only [TargetCoBinary.siteWord,contractWord,if_pos h]
    exact bracketPacket_read P W _ _
  · simp only [TargetCoBinary.siteWord,contractWord,if_neg h]

theorem binary_packetWord {m : ℕ} (u : Fin (m+1) → L₀) :
    TargetCoBinary.binary P W m (packetWord P W u) =
      (2:k)⁻¹ • ∑ i : Fin m, TargetUnary.sign k (fun j => (u j).1) i.castSucc •
        packetWord P W (contractWord P W u i) := by
  change TargetCoBinary.binary P W m (TargetAction.pure G₀ (fun j => (u j).1) (fun j => (u j).2)) = _
  rw [TargetCoBinary.binary_at]
  apply congrArg ((2:k)⁻¹ • ·)
  apply sum_congr rfl
  intro i _
  apply congrArg (fun z => TargetUnary.sign k (fun j => (u j).1) i.castSucc • PiTensorProduct.tprod k z)
  funext j
  exact pack_contractWord P W u i j

variable [CharZero k]

def raiseWord {m : ℕ} (u : Fin m → L₀) (i j : Fin m) : L₀ :=
  if j=i then derivativePacket P W (u j) else u j

theorem raiseWord_grade_at {m : ℕ} (u : Fin m → L₀) (i j : Fin m) :
    (raiseWord P W u i j).1 = (u j).1 + (if j=i then 1 else 0) := by
  by_cases h : j=i
  · simp only [raiseWord,if_pos h,derivativePacket]
  · simp only [raiseWord,if_neg h,add_zero]

theorem raiseWord_grade {m : ℕ} (u : Fin m → L₀) (i : Fin m) :
    (∑ j, (raiseWord P W u i j).1) = (∑ j, (u j).1)+1 := by
  simp only [raiseWord_grade_at,sum_add_distrib]
  simp

theorem unary_packetWord {m : ℕ} (u : Fin m → L₀) :
    TargetUnary.targetUnary P W m (packetWord P W u) =
      ∑ i : Fin m, TargetUnary.sign k (fun j => (u j).1) i • packetWord P W (raiseWord P W u i) := by
  change TargetUnary.targetUnary P W m (TargetAction.pure G₀ (fun j => (u j).1) (fun j => (u j).2)) = _
  rw [TargetUnary.target_at_pure]
  apply sum_congr rfl
  intro i _
  apply congrArg (fun z => TargetUnary.sign k (fun j => (u j).1) i • PiTensorProduct.tprod k z)
  funext j
  change (if j=i then packLetter P W (derivativePacket P W (u j)) else packLetter P W (u j)) =
    packLetter P W (raiseWord P W u i j)
  exact (apply_ite (packLetter P W) (j=i) (derivativePacket P W (u j)) (u j)).symm

#print axioms parity_packetWord
#print axioms contractWord_grade
#print axioms binary_packetWord
#print axioms raiseWord_grade
#print axioms unary_packetWord
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant

