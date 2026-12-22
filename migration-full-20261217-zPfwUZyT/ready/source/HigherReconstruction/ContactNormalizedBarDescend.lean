import HigherReconstruction.ContactNormalizedBarOuterLinear
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The complete fixed-degree signed boundary descends to actual homogeneous
quotient tensors, independently of the chosen linear lifts. This construction
has not assembled the degree direct sum or proved a square-zero differential. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar

open scoped TensorProduct
open Finset

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

def slotKernel (G : ℤ → Submodule k A) (unit : (1:A) ∈ G 0) (e : ℤ) : Submodule k (G e) :=
  if h : e = 0 then Submodule.span k ({⟨1,h.symm ▸ unit⟩} : Set (G e)) else ⊥

def homBoundary {n : ℕ} (G : ℤ → Submodule k A) (d : Fin (n+1) → ℤ) :
    MultilinearMap k (fun i : Fin (n+1) => G (d i)) (Outer k A n) :=
  (boundaryML d).compLinearMap (fun i => (G (d i)).subtype)

theorem annihilates_slot {n : ℕ} (G : ℤ → Submodule k A) (unit : (1:A) ∈ G 0)
    (d : Fin (n+1) → ℤ) (w : ∀ i, G (d i)) (i : Fin (n+1))
    (h : w i ∈ slotKernel (k:=k) G unit (d i)) : homBoundary G d w = 0 := by
  by_cases z : d i = 0
  · rw [slotKernel,dif_pos z] at h
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
    let u : G (d i) := ⟨1,z.symm ▸ unit⟩
    have e : w = Function.update w i (a • u) := by rw [show a • u = w i from ha,Function.update_eq_self]
    nth_rw 1 [e]
    rw [MultilinearMap.map_update_smul]
    have H : homBoundary (k:=k) G d (Function.update w i u) = 0 := by
      rw [homBoundary,MultilinearMap.compLinearMap_apply,boundaryML_apply]
      apply boundary_unit d _ i _ z
      rw [Function.update_self]
      rfl
    rw [H,smul_zero]
  · rw [slotKernel,dif_neg z,Submodule.mem_bot] at h
    exact (homBoundary G d).map_coord_zero i h

theorem same_representatives {n : ℕ} (G : ℤ → Submodule k A) (unit : (1:A) ∈ G 0)
    (d : Fin (n+1) → ℤ) (v w : ∀ i, G (d i))
    (h : ∀ i, v i - w i ∈ slotKernel (k:=k) G unit (d i)) : homBoundary G d v = homBoundary G d w := by
  apply sub_eq_zero.mp
  have H := (homBoundary (k:=k) G d).map_sub_map_piecewise v w Finset.univ
  simp only [Finset.piecewise_univ,mem_univ,true_implies] at H
  rw [H]
  apply sum_eq_zero
  intro i _
  apply annihilates_slot G unit d _ i
  simpa only [lt_irrefl, if_false, if_pos rfl] using h i

def slotLift (G : ℤ → Submodule k A) (unit : (1:A) ∈ G 0) (e : ℤ) :
    (G e ⧸ slotKernel G unit e) →ₗ[k] G e :=
  Classical.choose ((slotKernel G unit e).mkQ.exists_rightInverse_of_surjective
    (slotKernel G unit e).range_mkQ)

theorem slotLift_right (G : ℤ → Submodule k A) (unit : (1:A) ∈ G 0) (e : ℤ)
    (v : G e ⧸ slotKernel G unit e) : (slotKernel G unit e).mkQ (slotLift G unit e v) = v :=
  LinearMap.congr_fun (Classical.choose_spec
    ((slotKernel G unit e).mkQ.exists_rightInverse_of_surjective (slotKernel G unit e).range_mkQ)) v

def descended {n : ℕ} (G : ℤ → Submodule k A) (unit : (1:A) ∈ G 0)
    (d : Fin (n+1) → ℤ) :
    (⨂[k] (i : Fin (n+1)), G (d i) ⧸ slotKernel G unit (d i)) →ₗ[k] Outer k A n :=
  PiTensorProduct.lift ((homBoundary G d).compLinearMap (fun i => slotLift G unit (d i)))

theorem descended_word {n : ℕ} (G : ℤ → Submodule k A) (unit : (1:A) ∈ G 0)
    (d : Fin (n+1) → ℤ) (v : ∀ i, G (d i)) :
    descended G unit d (PiTensorProduct.tprod k (fun i => (slotKernel G unit (d i)).mkQ (v i))) =
      boundary (k:=k) d (fun i => (v i).val) := by
  rw [descended,PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply]
  have h (i : Fin (n+1)) :
      slotLift G unit (d i) ((slotKernel G unit (d i)).mkQ (v i)) - v i ∈ slotKernel G unit (d i) := by
    have K : slotLift G unit (d i) ((slotKernel G unit (d i)).mkQ (v i)) - v i ∈
        LinearMap.ker (slotKernel G unit (d i)).mkQ := by
      rw [LinearMap.mem_ker,map_sub,slotLift_right,sub_self]
    simpa only [Submodule.ker_mkQ] using K
  rw [same_representatives G unit d _ v h]
  simp only [homBoundary,MultilinearMap.compLinearMap_apply,boundaryML_apply]
  rfl

theorem descended_unique {n : ℕ} (G : ℤ → Submodule k A) (unit : (1:A) ∈ G 0)
    (d : Fin (n+1) → ℤ)
    (L : (⨂[k] (i : Fin (n+1)), G (d i) ⧸ slotKernel G unit (d i)) →ₗ[k] Outer k A n)
    (h : ∀ v : ∀ i, G (d i),
      L (PiTensorProduct.tprod k (fun i => (slotKernel G unit (d i)).mkQ (v i))) =
        boundary (k:=k) d (fun i => (v i).val)) : L = descended G unit d := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro w
  choose v hv using fun i => (slotKernel G unit (d i)).mkQ_surjective (w i)
  have e : (fun i => (slotKernel G unit (d i)).mkQ (v i)) = w := funext hv
  have a := h v
  have b := descended_word G unit d v
  rw [e] at a b
  exact a.trans b.symm

#print axioms annihilates_slot
#print axioms same_representatives
#print axioms descended_word
#print axioms descended_unique
end HigherReconstruction.ContactFormal.NormalizedBar
