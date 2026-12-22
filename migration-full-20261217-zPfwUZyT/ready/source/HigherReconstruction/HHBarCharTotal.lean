import HigherReconstruction.HHBarCharExponent
import Mathlib.Algebra.DirectSum.Module

/-!
# The finite-degree-support total of suspended Hochschild cohomology

This is the direct sum over integer degrees; each summand contains
arbitrary arity families. The bracket here is constructed from the
actual coderivation commutator on each homogeneous piece.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


namespace AlgebraBar
open scoped DirectSum
set_option maxHeartbeats 600000
variable (B : AlgebraBar k g)

def liePart (p q : ℤ) : B.HH p →ₗ[k] B.HH q →ₗ[k] B.HH (p+q) :=
  LinearMap.mk₂ k (B.bracket p q)
    (by
      intro x y z
      obtain ⟨a,rfl⟩ := B.cls_surjective p x
      obtain ⟨b,rfl⟩ := B.cls_surjective p y
      obtain ⟨c,rfl⟩ := B.cls_surjective q z
      rw [← map_add,bracket_mk,bracket_mk,bracket_mk,map_add,LinearMap.add_apply,map_add])
    (by
      intro r x z
      obtain ⟨a,rfl⟩ := B.cls_surjective p x
      obtain ⟨c,rfl⟩ := B.cls_surjective q z
      rw [← map_smul,bracket_mk,bracket_mk,map_smul,LinearMap.smul_apply,map_smul])
    (by
      intro x y z
      obtain ⟨a,rfl⟩ := B.cls_surjective p x
      obtain ⟨b,rfl⟩ := B.cls_surjective q y
      obtain ⟨c,rfl⟩ := B.cls_surjective q z
      rw [← map_add,bracket_mk,bracket_mk,bracket_mk,map_add,map_add])
    (by
      intro r x z
      obtain ⟨a,rfl⟩ := B.cls_surjective p x
      obtain ⟨c,rfl⟩ := B.cls_surjective q z
      rw [← map_smul,bracket_mk,bracket_mk,map_smul,map_smul])

local instance allAdd : ∀ i, AddCommMonoid (B.HH i) := fun _ => inferInstance
local instance allGroup : ∀ i, AddCommGroup (B.HH i) := fun _ => inferInstance
local instance allModule : ∀ i, Module k (B.HH i) := fun _ => inferInstance

abbrev Total := ⨁ p : ℤ, B.HH p

def inj (p : ℤ) : B.HH p →ₗ[k] B.Total := DirectSum.lof k ℤ B.HH p

theorem inj_coe (p : ℤ) (x : B.HH p) : (B.inj p x) p = x := DirectSum.lof_apply k p x

theorem inj_injective (p : ℤ) : Function.Injective (B.inj p) := by
  intro a b h
  have e := congrArg (fun z : B.Total => z p) h
  exact (B.inj_coe p a).symm.trans (e.trans (B.inj_coe p b))

def pack (p q : ℤ) : B.HH p →ₗ[k] B.HH q →ₗ[k] B.Total :=
  (LinearMap.compRight k (B.inj (p+q))).comp (B.liePart p q)

def lieRow (p : ℤ) : B.HH p →ₗ[k] B.Total →ₗ[k] B.Total :=
  (DirectSum.toModule k ℤ (B.HH p →ₗ[k] B.Total) (fun q => (B.pack p q).flip)).flip

def lie : B.Total →ₗ[k] B.Total →ₗ[k] B.Total :=
  DirectSum.toModule k ℤ (B.Total →ₗ[k] B.Total) B.lieRow

theorem lie_inj (x : B.HH p) (y : B.HH q) :
    B.lie (B.inj p x) (B.inj q y) = B.inj (p+q) (B.bracket p q x y) := by
  unfold lie inj
  rw [DirectSum.toModule_lof,lieRow,LinearMap.flip_apply,DirectSum.toModule_lof]
  rfl

theorem transport_inj {i j : ℤ} (e : i = j) (x : B.HH i) :
    B.inj j (B.transport e x) = B.inj i x := by subst j; rfl

theorem lie_ad (w : B.cycles 0) (z : B.HH p) :
    B.lie (B.inj 0 (B.cls 0 w)) (B.inj p z) = B.inj p (B.ad w p z) := by
  rw [lie_inj,ad_eq,transport_inj]

theorem lie_iterate (w : B.cycles 0) (z : B.HH p) (n : ℕ) :
    (⇑(B.lie (B.inj 0 (B.cls 0 w))))^[n] (B.inj p z) = B.inj p ((⇑(B.ad w p))^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,lie_ad,Function.iterate_succ_apply']

#print axioms lie
#print axioms lie_inj
#print axioms lie_iterate
end AlgebraBar
end HigherReconstruction.Characteristic
