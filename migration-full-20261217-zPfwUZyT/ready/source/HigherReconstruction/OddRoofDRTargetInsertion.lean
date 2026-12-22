import HigherReconstruction.OddRoofDRTargetPair
import HigherReconstruction.OddRoofDROrderedSplit
import HigherReconstruction.OddRoofPowerFactor

/-! The actual target binary contraction, once per two-element slot subset
on the true mixed graded tensor. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetPair
open Finset
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym (inversions)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym.Power
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 90000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)
local notation "OutT" => TargetAction.OutTensor (k:=k) P W
local notation "Sub" => A P W

def weaken (r s : ℤ) (h : s ≤ r) : Sub r →ₗ[k] Sub s :=
  DirectSum.toModule k ℤ _ (fun p =>
    (letter P W s p).comp (Submodule.inclusion (tail_mono P h)))

theorem weaken_at (r s : ℤ) (h : s ≤ r) (p : ℤ) (x : G P W r p) :
    weaken P W r s h (letter P W r p x) =
      letter P W s p (⟨x.val,tail_mono P h x.property⟩ : G P W s p) :=
  DirectSum.toModule_lof k p x

def single : OutT 1 ≃ₗ[k] Sub 1 := PiTensorProduct.subsingletonEquiv (0 : Fin 1)

def two : OutT 2 →ₗ[k] Sub 2 :=
  (TensorProduct.lift (graded P W 1 1)).comp
    ((TensorProduct.map (single P W).toLinearMap (single P W).toLinearMap).comp
      (OrderedSplit.out P W 1 1).toLinearMap)

theorem two_at (x : Fin 2 → Sub 1) :
    two P W (PiTensorProduct.tprod k x) = graded P W 1 1 (x 0) (x 1) := by
  change (TensorProduct.lift (graded P W 1 1))
    (TensorProduct.map (single P W).toLinearMap (single P W).toLinearMap
      (OrderedSplit.out P W 1 1 (PiTensorProduct.tprod k x))) = _
  rw [OrderedSplit.out_at,TensorProduct.map_tmul]
  change (TensorProduct.lift (graded P W 1 1))
    ((single P W (PiTensorProduct.tprod k _)) ⊗ₜ[k]
       (single P W (PiTensorProduct.tprod k _))) = _
  simp only [single,PiTensorProduct.subsingletonEquiv_apply_tprod,TensorProduct.lift.tmul]
  rfl

def head (n : ℕ) : OutT (2+n) →ₗ[k] Sub 2 ⊗[k] OutT n :=
  (TensorProduct.map (two P W) LinearMap.id).comp (OrderedSplit.out P W 2 n).toLinearMap

theorem head_at (n : ℕ) (x : Fin (2+n) → Sub 1) :
    head P W n (PiTensorProduct.tprod k x) =
      (graded P W 1 1 (x (Fin.castAdd n 0)) (x (Fin.castAdd n 1))) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun i => x (Fin.natAdd 2 i)) := by
  simp only [head,LinearMap.comp_apply,LinearEquiv.coe_coe,OrderedSplit.out_at,TensorProduct.map_tmul,
    LinearMap.id_apply,two_at]

def prepend (n : ℕ) : Sub 2 ⊗[k] OutT n →ₗ[k] OutT (1+n) :=
  (OrderedSplit.out P W 1 n).symm.toLinearMap.comp
    (TensorProduct.map ((single P W).symm.toLinearMap.comp (weaken P W 2 1 (by omega))) LinearMap.id)

theorem prepend_at (n : ℕ) (a : Sub 2) (x : Fin n → Sub 1) :
    prepend P W n (a ⊗ₜ[k] PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (Fin.append (fun _ : Fin 1 => weaken P W 2 1 (by omega) a) x) := by
  apply (OrderedSplit.out P W 1 n).injective
  simp only [prepend,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul,LinearMap.id_apply,single,PiTensorProduct.subsingletonEquiv_symm_apply,
    OrderedSplit.out_at,Fin.append_left,Fin.append_right]

def pair (n : ℕ) (τ : Slice.Cuts 2 n) : OutT (2+n) →ₗ[k] OutT (1+n) :=
  (prepend P W n).comp ((head P W n).comp ((TargetAction.outSigned P W (2+n)).act τ.val))

def Q₂ (n : ℕ) : OutT (2+n) →ₗ[k] OutT (1+n) :=
  ∑ τ : Slice.Cuts 2 n, pair P W n τ

def mixedPair {n : ℕ} (τ : Slice.Cuts 2 n) (d : Fin (2+n) → ℤ)
    (x : ∀ i, G P W 1 (d i)) : Sub 2 :=
  letter P W 2 (d (τ.val (Fin.castAdd n 0)) + d (τ.val (Fin.castAdd n 1)) + 1)
    (onGrade P W 1 1 _ _ (x (τ.val (Fin.castAdd n 0))) (x (τ.val (Fin.castAdd n 1))))

theorem pair_at {n : ℕ} (τ : Slice.Cuts 2 n) (d : Fin (2+n) → ℤ) (x : ∀ i, G P W 1 (d i)) :
    pair P W n τ (TargetAction.pure (G P W 1) d x) =
      Weight.χ k (inversions d τ.val) • PiTensorProduct.tprod k
        (Fin.append (fun _ : Fin 1 => weaken P W 2 1 (by omega) (mixedPair P W τ d x))
          (fun i => letter P W 1 (d (τ.val (Fin.natAdd 2 i))) (x (τ.val (Fin.natAdd 2 i))))) := by
  have h :
      (TargetAction.outSigned P W (2+n)).act τ.val (TargetAction.pure (G P W 1) d x) =
        Weight.χ k (inversions d τ.val) •
          PiTensorProduct.tprod k (fun i => letter P W 1 (d (τ.val i)) (x (τ.val i))) :=
    TargetAction.out_at P W τ.val d x
  rw [pair,LinearMap.comp_apply,LinearMap.comp_apply,h,map_smul,map_smul,head_at,prepend_at]
  rw [graded_at]
  rfl

theorem Q₂_at {n : ℕ} (d : Fin (2+n) → ℤ) (x : ∀ i, G P W 1 (d i)) :
    Q₂ P W n (TargetAction.pure (G P W 1) d x) =
      ∑ τ : Slice.Cuts 2 n, Weight.χ k (inversions d τ.val) • PiTensorProduct.tprod k
        (Fin.append (fun _ : Fin 1 => weaken P W 2 1 (by omega) (mixedPair P W τ d x))
          (fun i => letter P W 1 (d (τ.val (Fin.natAdd 2 i))) (x (τ.val (Fin.natAdd 2 i))))) := by
  simp only [Q₂,LinearMap.sum_apply,pair_at]

#print axioms two_at
#print axioms pair_at
#print axioms Q₂_at
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetPair
