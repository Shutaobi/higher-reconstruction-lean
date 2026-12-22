import HigherReconstruction.HRFormsCross
import Mathlib.LinearAlgebra.PiTensorProduct

/-! Signed scalar extension: after grouping the Lie tensor and the form
tensor, crossing restores the interlaced sign. In each multidegree the
formula is a linear map, not a formula depending on chosen decompositions. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight Finset
open scoped TensorProduct
variable {k : Type} [Field k] {n m r : ℕ}
variable {A B C : Type} [AddCommMonoid A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
set_option maxHeartbeats 900000

abbrev FormTensor (k : Type) [Field k] (n : ℕ) (e : Fin r → ℤ) :=
  ⨂[k] i, ↥(piece k n (e i))

def product (k : Type) [Field k] (n : ℕ) (e : Fin r → ℤ) :
    FormTensor k n e →ₗ[k] Forms k n :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin k r (Forms k n)).compLinearMap
    (fun i => (piece k n (e i)).subtype))

theorem product_pure (e : Fin r → ℤ) (a : ∀ i, piece k n (e i)) :
    product k n e (PiTensorProduct.tprod k a) = (List.ofFn (fun i => (a i).val)).prod := by
  rw [product,PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebraFin_apply]
  rfl

theorem product_hom (e : Fin r → ℤ) (a : FormTensor k n e) :
    product k n e a ∈ piece k n (∑ i, e i) := by
  induction a using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [map_smul,product_pure]
    exact (piece k n (∑ i, e i)).smul_mem c (hom_prod _ e (fun i => (v i).property))
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

def pullAll (k : Type) [Field k] (θ : Fin (m+1) → Fin (n+1)) (e : Fin r → ℤ) :
    FormTensor k n e →ₗ[k] FormTensor k m e :=
  PiTensorProduct.map (fun i => pullPiece k θ (e i))

theorem product_pull (θ : Fin (m+1) → Fin (n+1)) (e : Fin r → ℤ) (a : FormTensor k n e) :
    pull k θ (product k n e a) = product k m e (pullAll k θ e a) := by
  induction a using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    rw [map_smul,map_smul,map_smul,map_smul,pullAll,PiTensorProduct.map_tprod,
      product_pure,product_pure,map_list_prod,List.map_ofFn]
    rfl
  | add a b ha hb => simp only [map_add,ha,hb]

def atom (p e : Fin r → ℤ) (z : B) (a : Fin r → Forms k n) : B ⊗[k] Forms k n :=
  χ k (crossing p e) • (z ⊗ₜ[k] (List.ofFn a).prod)

def extend (n : ℕ) (p e : Fin r → ℤ) (F : A →ₗ[k] B) :
    A ⊗[k] FormTensor k n e →ₗ[k] B ⊗[k] Forms k n :=
  χ k (crossing p e) • TensorProduct.map F (product k n e)

theorem extend_pure (p e : Fin r → ℤ) (F : A →ₗ[k] B) (v : A) (a : ∀ i, piece k n (e i)) :
    extend n p e F (v ⊗ₜ[k] PiTensorProduct.tprod k a) =
      atom p e (F v) (fun i => (a i).val) := by
  rw [extend,LinearMap.smul_apply,TensorProduct.map_tmul,product_pure]
  rfl

theorem extend_pull (θ : Fin (m+1) → Fin (n+1)) (p e : Fin r → ℤ)
    (F : A →ₗ[k] B) (z : A ⊗[k] FormTensor k n e) :
    (pull k θ).toLinearMap.lTensor B (extend n p e F z) =
      extend m p e F ((pullAll k θ e).lTensor A z) := by
  induction z with
  | zero => simp
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    simp only [extend,LinearMap.smul_apply,TensorProduct.map_tmul,map_smul,
      LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,product_pull]

theorem extend_post (p e : Fin r → ℤ) (F : A →ₗ[k] B) (G : B →ₗ[k] C)
    (z : A ⊗[k] FormTensor k n e) :
    G.rTensor (Forms k n) (extend n p e F z) = extend n p e (G.comp F) z := by
  induction z with
  | zero => simp
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    simp only [extend,LinearMap.smul_apply,TensorProduct.map_tmul,map_smul,
      LinearMap.rTensor_tmul,LinearMap.comp_apply]

def vertical (k : Type) [Field k] (n : ℕ) (B : Type) [AddCommGroup B] [Module k B] (p : ℤ) :
    Module.End k (B ⊗[k] Forms k n) :=
  χ k p • (d k n).lTensor B

theorem vertical_pull (θ : Fin (m+1) → Fin (n+1)) (p : ℤ) (z : B ⊗[k] Forms k n) :
    (pull k θ).toLinearMap.lTensor B (vertical k n B p z) =
      vertical k m B p ((pull k θ).toLinearMap.lTensor B z) := by
  induction z with
  | zero => simp
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    simp only [vertical,LinearMap.smul_apply,map_smul,LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply,pull_d]

/-- The de Rham contribution to the signed commutator for any shifted row
of degree ε. This includes the sign from crossing the ith form through
the later Lie inputs after its degree is increased by one. -/
theorem atom_d (p e : Fin r → ℤ) (ε : ℤ) (z : B) (a : Fin r → Forms k n)
    (ha : ∀ j, Hom (e j) (a j)) :
    vertical k n B ((∑ i, p i)+ε) (atom p e z a) =
      χ k ε • ∑ i, χ k (pre (p+e) i + p i) • atom p (bump e i) z (replaceD a i) := by
  rw [vertical,LinearMap.smul_apply,atom,map_smul,LinearMap.lTensor_tmul,prod_diff a e ha,
    TensorProduct.tmul_sum,Finset.smul_sum,Finset.smul_sum,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_smul,atom,← mul_smul,← mul_smul,← mul_smul,← mul_smul,
    ← sign_sum,← sign_sum,← sign_sum,← sign_sum]
  have eq := differential_crossing p e i ε
  congr 2
  omega

#print axioms product_hom
#print axioms extend_pure
#print axioms extend_pull
#print axioms extend_post
#print axioms vertical_pull
#print axioms atom_d
end HigherReconstruction.HRForms
