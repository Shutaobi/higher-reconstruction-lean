import HigherReconstruction.OddRoofDRTargetCoUnary
import HigherReconstruction.OddRoofDRTargetInsertion

/-! One literal adjacent target binary insertion. The input is a true
mixed graded tensor, and the bracket is the actual shifted normalized
Hochschild bracket. The half belongs to the ordered coderivation
representing the binary bracket on invariant tensors. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetCoBinary
open Finset DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open Grid.Sym.Power.Slice (left right)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 120000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  (P : Palette k I) (W : ℕ)
local notation "A₀" => Out P W
local notation "O₀" => TargetAction.OutTensor (k:=k) P W
local notation "G₀" => TargetAction.Degree P W

def bracketLetter (x y : A₀) : A₀ :=
  TargetPair.weaken P W 2 1 (by omega) (TargetPair.graded P W 1 1 x y)

def atFront (b : ℕ) : O₀ (2+b) →ₗ[k] O₀ (1+b) :=
  (TargetPair.prepend P W b).comp (TargetPair.head P W b)

theorem atFront_at (b : ℕ) (x : Fin (2+b) → A₀) :
    atFront P W b (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (Fin.append (fun _ : Fin 1 =>
        bracketLetter P W (x (Fin.castAdd b 0)) (x (Fin.castAdd b 1)))
        (fun i => x (Fin.natAdd 2 i))) := by
  rw [atFront,LinearMap.comp_apply,TargetPair.head_at,TargetPair.prepend_at]
  rfl

def adjacent (a b : ℕ) : O₀ (a+(2+b)) →ₗ[k] O₀ (a+(1+b)) :=
  (2:k)⁻¹ • ((OrderedSplit.out P W a (1+b)).symm.toLinearMap.comp
    ((TensorProduct.map (TargetCoUnary.parity G₀ a) (atFront P W b)).comp
      (OrderedSplit.out P W a (2+b)).toLinearMap))

abbrev toLetter {m : ℕ} (d : Fin m → ℤ) (x : ∀ i, G₀ (d i)) (i : Fin m) : A₀ :=
  TargetPair.letter P W 1 (d i) (x i)

def result (a b : ℕ) (z : Fin (a+(2+b)) → A₀) : Fin (a+(1+b)) → A₀ :=
  Fin.append (left z)
    (Fin.append (fun _ : Fin 1 => bracketLetter P W
      (z (Fin.natAdd a (Fin.castAdd b 0))) (z (Fin.natAdd a (Fin.castAdd b 1))))
      (fun i => z (Fin.natAdd a (Fin.natAdd 2 i))))

theorem adjacent_at (a b : ℕ) (d : Fin (a+(2+b)) → ℤ) (x : ∀ i, G₀ (d i)) :
    adjacent P W a b (TargetAction.pure G₀ d x) =
      (2:k)⁻¹ • Weight.χ k (∑ i, left d i) • PiTensorProduct.tprod k
        (result P W a b (toLetter P W d x)) := by
  rw [adjacent,LinearMap.smul_apply]
  change _ • (OrderedSplit.out P W a (1+b)).symm
    (TensorProduct.map (TargetCoUnary.parity G₀ a) (atFront P W b)
      (OrderedSplit.out P W a (2+b) (TargetAction.pure G₀ d x))) = _
  rw [OrderedSplit.out_homogeneous,TensorProduct.map_tmul,TargetCoUnary.parity_at,
    ← TensorProduct.smul_tmul',map_smul]
  change _ • _ • (OrderedSplit.out P W a (1+b)).symm
    (PiTensorProduct.tprod k (left (toLetter P W d x)) ⊗ₜ[k]
      atFront P W b (PiTensorProduct.tprod k (right (toLetter P W d x)))) = _
  rw [atFront_at,OrderedSplit.out_join]
  rfl

def castOut {m n : ℕ} (e : m=n) : O₀ m ≃ₗ[k] O₀ n :=
  PiTensorProduct.reindex k (fun _ : Fin m => A₀) (finCongr e)

theorem castOut_word {m n : ℕ} (e : m=n) (z : Fin m → A₀) :
    castOut P W e (PiTensorProduct.tprod k z) =
      PiTensorProduct.tprod k (fun i => z ((finCongr e).symm i)) :=
  PiTensorProduct.reindex_tprod (finCongr e) z

theorem castOut_pure {m n : ℕ} (e : m=n) (d : Fin m → ℤ) (x : ∀ i, G₀ (d i)) :
    castOut P W e (TargetAction.pure G₀ d x) =
      TargetAction.pure G₀ (d ∘ (finCongr e).symm) (fun i => x ((finCongr e).symm i)) :=
  castOut_word P W e (toLetter P W d x)

def remainder {m : ℕ} (i : Fin m) : ℕ := m-(i.val+1)

theorem inWidth {m : ℕ} (i : Fin m) : i.val+(2+remainder i)=m+1 := by
  unfold remainder
  have h := i.isLt
  omega

theorem outWidth {m : ℕ} (i : Fin m) : i.val+(1+remainder i)=m := by
  unfold remainder
  have h := i.isLt
  omega

def site {m : ℕ} (i : Fin m) : O₀ (m+1) →ₗ[k] O₀ m :=
  (castOut P W (outWidth i)).toLinearMap.comp
    ((adjacent P W i.val (remainder i)).comp (castOut P W (inWidth i).symm).toLinearMap)

def binary (m : ℕ) : O₀ (m+1) →ₗ[k] O₀ m :=
  ∑ i : Fin m, site P W i

theorem binary_zero : binary P W 0 = 0 := by
  simp [binary]

#print axioms atFront_at
#print axioms adjacent_at
#print axioms castOut_pure
#print axioms binary_zero
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetCoBinary

