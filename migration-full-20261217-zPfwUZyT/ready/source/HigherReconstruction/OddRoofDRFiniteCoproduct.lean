import HigherReconstruction.OddRoofDRDeconcatenate
import HigherReconstruction.OddRoofDRWidths
import HigherReconstruction.OddRoofDRMixed
import HigherReconstruction.OddRoofDRTensorFubini

/-! Statement of the actual finite coproduct reader on homogeneous and
mixed input tensors. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.CutFactor
open Finset
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym (inversions)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym.Power
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W n : ℕ}

abbrev OutPair (l r : ℕ) :=
  (⨂[k] _ : Fin l, Out P W) ⊗[k] (⨂[k] _ : Fin r, Out P W)

def partition (a : Fin (n+1)) (τ : Slice.Cuts a.val (n-a.val)) :
    Fin a.val ⊕ Fin (n-a.val) ≃ Fin n :=
  (finSumFinEquiv.trans τ.val).trans (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)))

@[simp] theorem part_left (a : Fin (n+1)) (τ : Slice.Cuts a.val (n-a.val)) (i : Fin a.val) :
    partition a τ (Sum.inl i) = leftAt a τ i := by
  simp only [partition,Equiv.trans_apply,finSumFinEquiv_apply_left]
  rfl

@[simp] theorem part_right (a : Fin (n+1)) (τ : Slice.Cuts a.val (n-a.val)) (i : Fin (n-a.val)) :
    partition a τ (Sum.inr i) = rightAt a τ i := by
  simp only [partition,Equiv.trans_apply,finSumFinEquiv_apply_right]
  rfl

def shuffleSign (k : Type) [Field k] (degree : Fin n → ℤ)
    (a : Fin (n+1)) (τ : Slice.Cuts a.val (n-a.val)) : k :=
  Weight.χ k (inversions (degree ∘ finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt))) τ.val)

variable (T : Series P W) (degree rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)
  (l r : ℕ)

private def pairReader (a : Fin (n+1)) (τ : Slice.Cuts a.val (n-a.val)) :
    (⨂[k] i, Piece k I W degree rate i) →ₗ[k] OutPair (P:=P) (W:=W) l r :=
  (TensorProduct.map
    (component T (degree ∘ (partition a τ ∘ Sum.inl)) (rate ∘ (partition a τ ∘ Sum.inl))
      (fun i => hr (partition a τ (Sum.inl i))) l)
    (component T (degree ∘ (partition a τ ∘ Sum.inr)) (rate ∘ (partition a τ ∘ Sum.inr))
      (fun i => hr (partition a τ (Sum.inr i))) r)).comp
      (OrderedSplit.input degree rate (partition a τ)).toLinearMap

def cutCoproduct :
    (⨂[k] i, Piece k I W degree rate i) →ₗ[k] OutPair (P:=P) (W:=W) l r :=
  ∑ a : Fin (n+1), ∑ τ : Slice.Cuts a.val (n-a.val),
    shuffleSign k degree a τ • pairReader T degree rate hr l r a τ

theorem cutCoproduct_at (x : ∀ i, Piece k I W degree rate i) :
    cutCoproduct T degree rate hr l r (PiTensorProduct.tprod k x) =
      ∑ a : Fin (n+1), ∑ τ : Slice.Cuts a.val (n-a.val), shuffleSign k degree a τ •
        (component T (degree ∘ leftAt a τ) (rate ∘ leftAt a τ) (fun i => hr (leftAt a τ i)) l
          (PiTensorProduct.tprod k (fun i => x (leftAt a τ i))) ⊗ₜ[k]
         component T (degree ∘ rightAt a τ) (rate ∘ rightAt a τ) (fun i => hr (rightAt a τ i)) r
          (PiTensorProduct.tprod k (fun i => x (rightAt a τ i)))) := by
  simp only [cutCoproduct,LinearMap.sum_apply,LinearMap.smul_apply,pairReader,LinearMap.comp_apply]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro τ _
  have hl : partition a τ ∘ Sum.inl = leftAt a τ := funext (part_left a τ)
  have hh : partition a τ ∘ Sum.inr = rightAt a τ := funext (part_right a τ)
  have read : (OrderedSplit.input degree rate (partition a τ)).toLinearMap
      (PiTensorProduct.tprod k x) =
        (PiTensorProduct.tprod k (fun i => x (partition a τ (Sum.inl i)))) ⊗ₜ[k]
        (PiTensorProduct.tprod k (fun i => x (partition a τ (Sum.inr i)))) :=
    OrderedSplit.input_at degree rate (partition a τ) x
  let A := component T (degree ∘ (partition a τ ∘ Sum.inl)) (rate ∘ (partition a τ ∘ Sum.inl))
    (fun i => hr ((partition a τ ∘ Sum.inl) i)) l
  let B := component T (degree ∘ (partition a τ ∘ Sum.inr)) (rate ∘ (partition a τ ∘ Sum.inr))
    (fun i => hr ((partition a τ ∘ Sum.inr) i)) r
  calc
    _ = shuffleSign k degree a τ • TensorProduct.map A B
        ((PiTensorProduct.tprod k (fun i => x ((partition a τ ∘ Sum.inl) i))) ⊗ₜ[k]
         (PiTensorProduct.tprod k (fun i => x ((partition a τ ∘ Sum.inr) i)))) :=
      congrArg (fun v => shuffleSign k degree a τ • TensorProduct.map A B v) read
    _ = _ := by
      rw [TensorProduct.map_tmul]
      dsimp only [A,B]
      rw [hl,hh]

theorem finite_coproduct :
    (OrderedSplit.out P W l r).toLinearMap.comp (component T degree rate hr (l+r)) =
      cutCoproduct T degree rate hr l r := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [deconcatenate_terms,sum_width_pieces,cutCoproduct_at]
  apply sum_congr rfl
  intro a _
  let L (c : Cut a.val l) (τ : Slice.Cuts a.val (n-a.val)) (π : Equiv.Perm (Fin a.val)) :
      ⨂[k] _ : Fin l, Out P W :=
    (Weight.χ k (inversions (degree ∘ leftAt a τ) π) * internal k c) •
      term T (degree ∘ leftAt a τ) (rate ∘ leftAt a τ) (fun i => hr (leftAt a τ i))
        c π (PiTensorProduct.tprod k (fun i => x (leftAt a τ i)))
  let R (d : Cut (n-a.val) r) (τ : Slice.Cuts a.val (n-a.val)) (σ : Equiv.Perm (Fin (n-a.val))) :
      ⨂[k] _ : Fin r, Out P W :=
    (Weight.χ k (inversions (degree ∘ rightAt a τ) σ) * internal k d) •
      term T (degree ∘ rightAt a τ) (rate ∘ rightAt a τ) (fun i => hr (rightAt a τ i))
        d σ (PiTensorProduct.tprod k (fun i => x (rightAt a τ i)))
  simp only [component,LinearMap.sum_apply,LinearMap.smul_apply]
  exact OrderedSplit.Fubini.regroup (shuffleSign k degree a) L R

def mixedCoproduct :
    Mixed.sourceTensor k I W rate →ₗ[k] OutPair (P:=P) (W:=W) l r :=
  PiTensorProduct.lift (Mixed.glue (fun d =>
    (cutCoproduct T d rate hr l r).compMultilinearMap (PiTensorProduct.tprod k)))

theorem mixedCoproduct_at (d : Fin n → ℤ) (x : ∀ i, Piece k I W d rate i) :
    mixedCoproduct T rate hr l r (Mixed.pureInput rate d x) =
      cutCoproduct T d rate hr l r (PiTensorProduct.tprod k x) := by
  rw [mixedCoproduct,Mixed.pureInput,PiTensorProduct.lift.tprod]
  exact Mixed.glue_at (M:=fun i e => Mixed.Grade k I W (rate i) e)
    (fun e : Fin n → ℤ =>
      (cutCoproduct T e rate hr l r).compMultilinearMap (PiTensorProduct.tprod k)) d x

theorem mixed_finite_coproduct :
    (OrderedSplit.out P W l r).toLinearMap.comp (Mixed.assemble T rate hr (l+r)) =
      mixedCoproduct T rate hr l r := by
  apply Mixed.mixed_ext
  intro d x
  rw [LinearMap.comp_apply,Mixed.assemble_at,mixedCoproduct_at]
  exact LinearMap.congr_fun (finite_coproduct T d rate hr l r) (PiTensorProduct.tprod k x)

#print axioms cutCoproduct_at
#print axioms finite_coproduct
#print axioms mixed_finite_coproduct
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.CutFactor
