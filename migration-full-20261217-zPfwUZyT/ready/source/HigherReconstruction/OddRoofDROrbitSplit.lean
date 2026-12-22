import HigherReconstruction.OddRoofDROrderedSplit
import HigherReconstruction.OddRoofPowerSigns

/-! The unnormalized source orbit sum transports the signed unshuffle
coproduct to ordered deconcatenation on the actual graded tensors. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.OrbitSplit
open Finset
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym.Power
open TargetAction
open scoped TensorProduct DirectSum Classical

variable {k : Type} [Field k] (G : ℤ → Type)
  [∀ d, AddCommGroup (G d)] [∀ d, Module k (G d)] {l r : ℕ}

def split (l r : ℕ) :
    Tensor (k:=k) G (l+r) ≃ₗ[k] Tensor (k:=k) G l ⊗[k] Tensor (k:=k) G r :=
  OrderedSplit.along (fun _ : Fin (l+r) => Graded G) finSumFinEquiv

theorem split_pure (d : Fin (l+r) → ℤ) (x : ∀ i, G (d i)) :
    split G l r (pure G d x) =
      pure G (Slice.left d) (fun i => x (Fin.castAdd r i)) ⊗ₜ[k]
      pure G (Slice.right d) (fun i => x (Fin.natAdd l i)) := by
  simp only [split,TargetAction.pure,OrderedSplit.along_at,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
  rfl

def leftPure (d : Fin (l+r) → ℤ) (x : ∀ i, G (d i)) (τ : Slice.Cuts l r) :
    Tensor (k:=k) G l :=
  pure G (Slice.left (d ∘ τ.val)) (fun i => x (τ.val (Fin.castAdd r i)))

def rightPure (d : Fin (l+r) → ℤ) (x : ∀ i, G (d i)) (τ : Slice.Cuts l r) :
    Tensor (k:=k) G r :=
  pure G (Slice.right (d ∘ τ.val)) (fun i => x (τ.val (Fin.natAdd l i)))

theorem split_act_term (d : Fin (l+r) → ℤ) (x : ∀ i, G (d i))
    (τ : Slice.Cuts l r) (π : Equiv.Perm (Fin l)) (σ : Equiv.Perm (Fin r)) :
    split G l r (act G (τ.val * Slice.join π σ) (pure G d x)) =
      Weight.χ k (inversions d τ.val) •
        (act G π (leftPure G d x τ) ⊗ₜ[k] act G σ (rightPure G d x τ)) := by
  rw [act_at,map_smul,split_pure,sign_cocycle,Slice.join_inv,Weight.sign_sum]
  unfold leftPure rightPure
  rw [act_at,act_at,TensorProduct.smul_tmul_smul,smul_smul]
  let V {m : ℕ} (v : Fin m → Fin (l+r)) : Tensor (k:=k) G m :=
    TargetAction.pure G (d ∘ v) (fun i => x (v i))
  apply congrArg (fun z => (Weight.χ k (inversions d τ.val) *
    (Weight.χ k (inversions (Slice.left (d ∘ τ.val)) π) *
      Weight.χ k (inversions (Slice.right (d ∘ τ.val)) σ))) • z)
  apply congrArg₂ (fun v w => v ⊗ₜ[k] w)
  · apply congrArg V
    funext i
    simp only [Equiv.Perm.mul_apply,Slice.front]
  · apply congrArg V
    funext i
    simp only [Equiv.Perm.mul_apply,Slice.back]

theorem orbit_deconcatenate (d : Fin (l+r) → ℤ) (x : ∀ i, G (d i)) :
    split G l r (Action.orbit (signed G (l+r)) (pure G d x)) =
      ∑ τ : Slice.Cuts l r, Weight.χ k (inversions d τ.val) •
        (Action.orbit (signed G l) (leftPure G d x τ) ⊗ₜ[k]
         Action.orbit (signed G r) (rightPure G d x τ)) := by
  simp only [Action.orbit_apply,map_sum,TargetAction.signed]
  rw [Slice.reindex]
  apply sum_congr rfl
  intro τ _
  simp only [split_act_term]
  rw [TensorProduct.sum_tmul,Finset.smul_sum]
  apply sum_congr rfl
  intro π _
  rw [TensorProduct.tmul_sum,Finset.smul_sum]

#print axioms split_pure
#print axioms split_act_term
#print axioms orbit_deconcatenate
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.OrbitSplit
