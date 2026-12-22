import HigherReconstruction.OddRoofDRTargetUnary
import HigherReconstruction.OddRoofDROrbitSplit

/-! The literal unary differential is a graded coderivation for every
ordered split of the actual mixed target tensors. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetCoUnary
open Finset DiscChart TargetAction TargetUnary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open Grid.Sym.Power.Slice (left right)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 110000

variable {k : Type} [Field k] (G : ℤ → Type)
  [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)]
  (δ : ∀ p, G p →ₗ[k] G (p+1))
  {l r : ℕ}

def parityLetter : Graded G →ₗ[k] Graded G :=
  DirectSum.toModule k ℤ _ (fun p => Weight.χ k p • letter (k:=k) G p)

theorem parityLetter_at (p : ℤ) (x : G p) :
    parityLetter (k:=k) G (letter (k:=k) G p x) = Weight.χ k p • letter (k:=k) G p x :=
  DirectSum.toModule_lof k p x

def parity (m : ℕ) : Tensor (k:=k) G m →ₗ[k] Tensor (k:=k) G m :=
  PiTensorProduct.map (fun _ : Fin m => parityLetter (k:=k) G)

theorem χ_sum {J : Type} (s : Finset J) (d : J → ℤ) :
    Weight.χ k (∑ i ∈ s, d i) = ∏ i ∈ s, Weight.χ k (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Weight.χ]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,Weight.sign_sum,ih]

theorem parity_at {m : ℕ} (d : Fin m → ℤ) (x : ∀ i, G (d i)) :
    parity (k:=k) G m (pure G d x) = Weight.χ k (∑ i, d i) • pure G d x := by
  rw [parity,TargetAction.pure,PiTensorProduct.map_tprod]
  simp only [parityLetter_at]
  rw [(PiTensorProduct.tprod k).map_smul_univ,← χ_sum (k:=k)]

theorem cast_lt_nat (i : Fin l) (j : Fin r) :
    Fin.castAdd r i < Fin.natAdd l j := by
  change i.val < l+j.val
  omega

theorem sign_left (d : Fin (l+r) → ℤ) (i : Fin l) :
    TargetUnary.sign k d (Fin.castAdd r i) = TargetUnary.sign k (left d) i := by
  have h₀ (j : Fin l) : Fin.castAdd r j < Fin.castAdd r i ↔ j < i := Iff.rfl
  have h₁ (j : Fin r) : ¬ Fin.natAdd l j < Fin.castAdd r i := (cast_lt_nat i j).not_gt
  rw [TargetUnary.sign,TargetUnary.sign,Finset.sum_filter,Finset.sum_filter,Fin.sum_univ_add]
  simp only [h₀,h₁,if_false,sum_const_zero,add_zero,Grid.Sym.Power.Slice.left]

theorem sign_right (d : Fin (l+r) → ℤ) (i : Fin r) :
    TargetUnary.sign k d (Fin.natAdd l i) = Weight.χ k (∑ j, left d j) * TargetUnary.sign k (right d) i := by
  have h₀ (j : Fin l) : Fin.castAdd r j < Fin.natAdd l i := cast_lt_nat j i
  have h₁ (j : Fin r) : Fin.natAdd l j < Fin.natAdd l i ↔ j < i := by
    change l+j.val < l+i.val ↔ j.val < i.val
    omega
  rw [TargetUnary.sign,TargetUnary.sign,Finset.sum_filter,Finset.sum_filter,Fin.sum_univ_add,Weight.sign_sum]
  simp only [h₀,if_true,h₁,Grid.Sym.Power.Slice.left,Grid.Sym.Power.Slice.right]

def marked {m : ℕ} (d : Fin m → ℤ) (x : ∀ i, G (d i)) (i j : Fin m) : Graded G :=
  if j=i then letter (k:=k) G (d j+1) (δ (d j) (x j)) else letter (k:=k) G (d j) (x j)

theorem word_split (z : Fin (l+r) → Graded G) :
    OrbitSplit.split G l r (PiTensorProduct.tprod k z) =
      PiTensorProduct.tprod k (left z) ⊗ₜ[k] PiTensorProduct.tprod k (right z) := by
  unfold OrbitSplit.split
  rw [OrderedSplit.along_at]
  rfl

theorem mark_left (d : Fin (l+r) → ℤ) (x : ∀ i, G (d i)) (i : Fin l) :
    OrbitSplit.split G l r (PiTensorProduct.tprod k (marked G δ d x (Fin.castAdd r i))) =
      PiTensorProduct.tprod k (marked G δ (left d) (fun j => x (Fin.castAdd r j)) i) ⊗ₜ[k]
        pure G (right d) (fun j => x (Fin.natAdd l j)) := by
  rw [word_split]
  apply congrArg₂ (fun a b => a ⊗ₜ[k] b) <;> apply congrArg (PiTensorProduct.tprod k)
  · funext j
    have e : Fin.castAdd r j = Fin.castAdd r i ↔ j=i := by simp
    simp only [marked,Grid.Sym.Power.Slice.left,e]
  · funext j
    have e : Fin.natAdd l j ≠ Fin.castAdd r i := (cast_lt_nat i j).ne.symm
    simp only [marked,Grid.Sym.Power.Slice.right,e,if_false]

theorem mark_right (d : Fin (l+r) → ℤ) (x : ∀ i, G (d i)) (i : Fin r) :
    OrbitSplit.split G l r (PiTensorProduct.tprod k (marked G δ d x (Fin.natAdd l i))) =
      pure G (left d) (fun j => x (Fin.castAdd r j)) ⊗ₜ[k]
        PiTensorProduct.tprod k (marked G δ (right d) (fun j => x (Fin.natAdd l j)) i) := by
  rw [word_split]
  apply congrArg₂ (fun a b => a ⊗ₜ[k] b) <;> apply congrArg (PiTensorProduct.tprod k)
  · funext j
    have e : Fin.castAdd r j ≠ Fin.natAdd l i := (cast_lt_nat j i).ne
    simp only [marked,Grid.Sym.Power.Slice.left,e,if_false]
  · funext j
    have e : Fin.natAdd l j = Fin.natAdd l i ↔ j=i := by simp
    simp only [marked,Grid.Sym.Power.Slice.right,e]

theorem unary_point (d : Fin (l+r) → ℤ) (x : ∀ i, G (d i)) :
    OrbitSplit.split G l r (unary G δ (pure G d x)) =
      unary G δ (pure G (left d) (fun i => x (Fin.castAdd r i))) ⊗ₜ[k]
        pure G (right d) (fun i => x (Fin.natAdd l i)) +
      parity (k:=k) G l (pure G (left d) (fun i => x (Fin.castAdd r i))) ⊗ₜ[k]
        unary G δ (pure G (right d) (fun i => x (Fin.natAdd l i))) := by
  rw [TargetUnary.at_pure G δ d x,map_sum,Fin.sum_univ_add,
    TargetUnary.at_pure G δ (left d) (fun i => x (Fin.castAdd r i)),
    TargetUnary.at_pure G δ (right d) (fun i => x (Fin.natAdd l i)),parity_at (k:=k),
    TensorProduct.sum_tmul,TensorProduct.tmul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    rw [map_smul,sign_left]
    change _ • OrbitSplit.split G l r (PiTensorProduct.tprod k (marked G δ d x (Fin.castAdd r i))) = _
    rw [mark_left,TensorProduct.smul_tmul']
    rfl
  · apply sum_congr rfl
    intro i _
    rw [map_smul,sign_right]
    change _ • OrbitSplit.split G l r (PiTensorProduct.tprod k (marked G δ d x (Fin.natAdd l i))) = _
    rw [mark_right,TensorProduct.smul_tmul_smul]
    rfl

theorem unary_deconcat (l r : ℕ) :
    (OrbitSplit.split G l r).toLinearMap.comp (unary G δ) =
      (TensorProduct.map (unary G δ) (LinearMap.id : Tensor (k:=k) G r →ₗ[k] Tensor (k:=k) G r)).comp
        (OrbitSplit.split G l r).toLinearMap +
      (TensorProduct.map (parity (k:=k) G l) (unary G δ)).comp (OrbitSplit.split G l r).toLinearMap := by
  refine TargetAction.tensor_ext (k:=k) (m:=l+r) G
    (Z:=Tensor (k:=k) G l ⊗[k] Tensor (k:=k) G r) ?_
  intro d x
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearEquiv.coe_coe]
  rw [OrbitSplit.split_pure,TensorProduct.map_tmul,TensorProduct.map_tmul,LinearMap.id_apply]
  exact unary_point G δ d x

variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k] (P : Palette k I) (W : ℕ)

theorem target_unary_deconcat (l r : ℕ) :
    (OrderedSplit.out P W l r).toLinearMap.comp (targetUnary P W (l+r)) =
      (TensorProduct.map (targetUnary P W l) (LinearMap.id : OutTensor (k:=k) P W r →ₗ[k] _)).comp
        (OrderedSplit.out P W l r).toLinearMap +
      (TensorProduct.map (parity (Degree P W) l) (targetUnary P W r)).comp
        (OrderedSplit.out P W l r).toLinearMap :=
  unary_deconcat (Degree P W) (targetD P W) l r

#print axioms sign_left
#print axioms sign_right
#print axioms unary_deconcat
#print axioms target_unary_deconcat
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetCoUnary

