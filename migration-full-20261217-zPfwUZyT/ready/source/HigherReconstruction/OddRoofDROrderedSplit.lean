import HigherReconstruction.OddRoofDRTargetAction

/-! The literal split of an ordered tensor into its left and right
tensor factors. This is a linear isomorphism, with no shuffle factor.
The two split indices can also come from any explicit dependent
partition of the actual positive input tensor. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.OrderedSplit
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped TensorProduct

set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 60000

section Generic
variable {k : Type} [Field k] {A B S : Type*}
  (D : S → Type*) [∀ i, AddCommMonoid (D i)] [∀ i, Module k (D i)]
  (e : A ⊕ B ≃ S)

def along :
    (⨂[k] i, D i) ≃ₗ[k]
      (⨂[k] j : A, D (e (Sum.inl j))) ⊗[k] (⨂[k] j : B, D (e (Sum.inr j))) := by
  letI : ∀ i : A ⊕ B, AddCommMonoid ((D ∘ e) i) := fun i =>
    inferInstanceAs (AddCommMonoid (D (e i)))
  letI : ∀ i : A ⊕ B, Module k ((D ∘ e) i) := fun i =>
    inferInstanceAs (Module k (D (e i)))
  exact (PiTensorProduct.reindex k D e.symm).trans
    (PiTensorProduct.tmulEquivDep k (D ∘ e)).symm

theorem along_at (x : ∀ i, D i) :
    along D e (PiTensorProduct.tprod k x) =
      (PiTensorProduct.tprod k (fun a : A => x (e (Sum.inl a)))) ⊗ₜ[k]
        (PiTensorProduct.tprod k (fun b : B => x (e (Sum.inr b)))) := by
  letI : ∀ i : A ⊕ B, AddCommMonoid ((D ∘ e) i) := fun i =>
    inferInstanceAs (AddCommMonoid (D (e i)))
  letI : ∀ i : A ⊕ B, Module k ((D ∘ e) i) := fun i =>
    inferInstanceAs (Module k (D (e i)))
  let F := (PiTensorProduct.tmulEquivDep k (D ∘ e)).symm
  change F ((PiTensorProduct.reindex k D e.symm) (PiTensorProduct.tprod k x)) = _
  have q : PiTensorProduct.reindex k D e.symm (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (fun i => x (e i)) := by
    simpa only [Equiv.symm_symm] using (PiTensorProduct.reindex_tprod e.symm x)
  exact (congrArg F q).trans (PiTensorProduct.tmulEquivDep_symm_apply k (D ∘ e) _)

theorem along_join (x : ∀ i, D i) :
    (along D e).symm
      ((PiTensorProduct.tprod k (fun a : A => x (e (Sum.inl a)))) ⊗ₜ[k]
       (PiTensorProduct.tprod k (fun b : B => x (e (Sum.inr b))))) =
      PiTensorProduct.tprod k x := by
  rw [← along_at D e x,LinearEquiv.symm_apply_apply]

end Generic

section Out
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  (P : Palette k I) (W l r : ℕ)

def out :
    (⨂[k] _ : Fin (l+r), Out P W) ≃ₗ[k]
      (⨂[k] _ : Fin l, Out P W) ⊗[k] (⨂[k] _ : Fin r, Out P W) :=
  along (fun _ : Fin (l+r) => Out P W) finSumFinEquiv

theorem out_at (x : Fin (l+r) → Out P W) :
    out P W l r (PiTensorProduct.tprod k x) =
      (PiTensorProduct.tprod k (fun a => x (Fin.castAdd r a))) ⊗ₜ[k]
        (PiTensorProduct.tprod k (fun b => x (Fin.natAdd l b))) := by
  simpa only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right] using
    (along_at (fun _ : Fin (l+r) => Out P W) finSumFinEquiv x)

theorem out_homogeneous (d : Fin (l+r) → ℤ)
    (x : ∀ i, TargetAction.Degree P W (d i)) :
    out P W l r (TargetAction.pure (TargetAction.Degree P W) d x) =
      (TargetAction.pure (TargetAction.Degree P W) (fun a => d (Fin.castAdd r a))
        (fun a => x (Fin.castAdd r a))) ⊗ₜ[k]
        (TargetAction.pure (TargetAction.Degree P W) (fun b => d (Fin.natAdd l b))
          (fun b => x (Fin.natAdd l b))) :=
  out_at P W l r (fun i => TargetAction.letter (k:=k) (TargetAction.Degree P W) (d i) (x i))

theorem out_join (x : Fin l → Out P W) (y : Fin r → Out P W) :
    (out P W l r).symm ((PiTensorProduct.tprod k x) ⊗ₜ[k] (PiTensorProduct.tprod k y)) =
      PiTensorProduct.tprod k (Fin.append x y) := by
  apply (out P W l r).injective
  rw [LinearEquiv.apply_symm_apply,out_at]
  simp only [Fin.append_left,Fin.append_right]

end Out

section Input
variable {k I : Type} [Field k] [DecidableEq I] {n l r W : ℕ}
  (d rate : Fin n → ℤ) (e : Fin l ⊕ Fin r ≃ Fin n)

def input :
    (⨂[k] i, Piece k I W d rate i) ≃ₗ[k]
      (⨂[k] a : Fin l, Piece k I W d rate (e (Sum.inl a))) ⊗[k]
        (⨂[k] b : Fin r, Piece k I W d rate (e (Sum.inr b))) :=
  along (Piece k I W d rate) e

theorem input_at (x : ∀ i, Piece k I W d rate i) :
    input d rate e (PiTensorProduct.tprod k x) =
      (PiTensorProduct.tprod k (fun a => x (e (Sum.inl a)))) ⊗ₜ[k]
        (PiTensorProduct.tprod k (fun b => x (e (Sum.inr b)))) :=
  along_at (Piece k I W d rate) e x
end Input

#print axioms along_at
#print axioms along_join
#print axioms out_at
#print axioms out_homogeneous
#print axioms out_join
#print axioms input_at

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.OrderedSplit
end
