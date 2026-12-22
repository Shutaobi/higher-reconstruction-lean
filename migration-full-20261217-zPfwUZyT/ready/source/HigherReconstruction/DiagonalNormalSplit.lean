import HigherReconstruction.ContactNormalizedBarDescend
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

def sepIndex (n : ℕ) : Fin (n+1) ≃ PUnit.{1} ⊕ Fin n :=
  (finSuccEquiv n).trans ((Equiv.optionEquivSumPUnit (Fin n)).trans (Equiv.sumComm _ _))

theorem sep_l : (sepIndex n).symm (.inl PUnit.unit) = 0 := by
  change (finSuccEquiv n).symm none = 0
  exact finSuccEquiv_symm_none

theorem sep_r (i : Fin n) : (sepIndex n).symm (.inr i) = i.succ := by
  change (finSuccEquiv n).symm (some i) = i.succ
  exact finSuccEquiv_symm_some _

def separate (k A : Type) [Field k] [Ring A] [Algebra k A] (n : ℕ) :
    Word k A (n+1) ≃ₗ[k] Aug k A ⊗[k] Word k A n :=
  (PiTensorProduct.reindex k (fun _ => Aug k A) (sepIndex n)).trans
    ((PiTensorProduct.tmulEquiv k (Aug k A)).symm.trans
      (TensorProduct.congr (PiTensorProduct.subsingletonEquiv PUnit.unit)
        (LinearEquiv.refl _ _)))

def rest {B : Type} (w : Fin (n+1) → B) : Fin n → B := fun i => w i.succ

@[simp] theorem rest_cons {B : Type} (x : B) (w : Fin n → B) :
    rest (Fin.cons x w : Fin (n+1) → B) = w := by
  funext j
  simp [rest]

theorem separate_apply (w : Fin (n+1) → A) :
    separate k A n (letterTensor w) = norm (w 0) ⊗ₜ[k] letterTensor (rest w) := by
  simp only [separate,letterTensor,LinearEquiv.trans_apply,PiTensorProduct.reindex_tprod,
    PiTensorProduct.tmulEquiv_symm_apply,TensorProduct.congr_tmul,
    PiTensorProduct.subsingletonEquiv_apply_tprod,LinearEquiv.refl_apply,sep_l,sep_r]
  rfl

theorem separate_cons (x : A) (w : Fin n → A) :
    (separate k A n).symm (norm x ⊗ₜ[k] letterTensor w) =
      letterTensor (Fin.cons x w : Fin (n+1) → A) := by
  apply (separate k A n).symm_apply_eq.mpr
  rw [separate_apply]
  simp

abbrev term (a : A) (w : Fin n → A) (b : A) : Outer k A n :=
  outer a (letterTensor w) b

theorem term_ext {W : Type} [AddCommGroup W] [Module k W]
    {f g : Outer k A n →ₗ[k] W}
    (e : ∀ (a : A) (w : Fin n → A) (b : A), f (term a w b) = g (term a w b)) : f = g := by
  refine TensorProduct.ext' fun a => ?_
  let l : Word k A n ⊗[k] A →ₗ[k] Outer k A n := TensorProduct.mk _ _ _ a
  suffices F : f.comp l = g.comp l from LinearMap.congr_fun F
  refine TensorProduct.ext' fun w b => ?_
  exact LinearMap.congr_fun (lin_ext (f:=f.comp (outerSlot a b)) (g:=g.comp (outerSlot a b))
    (fun v => e a v b)) w

#print axioms separate_apply
#print axioms term_ext
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
