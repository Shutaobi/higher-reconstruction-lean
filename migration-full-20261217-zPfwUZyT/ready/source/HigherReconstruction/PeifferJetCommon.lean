import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Common overfield for two embeddings of a coefficient field
The field L may differ from both fields: it is a residue field at a
chosen maximal ideal of the tensor product. The algebra maps from
the original k₀ are the two specified embeddings, not chosen anew. -/
noncomputable section
namespace HigherReconstruction.ContactDescent
open scoped TensorProduct
universe a u v w z
variable (k₀ : Type a) (k : Type u) (K : Type v)
    [Field k₀] [Field k] [Field K] [Algebra k₀ k] [Algebra k₀ K]
set_option maxHeartbeats 1250000
set_option maxRecDepth 3800

structure Amalgam where
  L : Type (max u v)
  [field : Field L]
  left : k →+* L
  right : K →+* L
  injective_left : Function.Injective left
  injective_right : Function.Injective right
  same : left.comp (algebraMap k₀ k) = right.comp (algebraMap k₀ K)

attribute [instance] Amalgam.field

theorem scalar_projection : ∃ f : K →ₗ[k₀] k₀, f 1 = 1 := by
  let a := Algebra.linearMap k₀ K
  obtain ⟨f,hf⟩ := a.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k₀ K).injective)
  exact ⟨f,by simpa [a] using DFunLike.congr_fun hf 1⟩

theorem tensor_nontrivial : Nontrivial (k ⊗[k₀] K) := by
  obtain ⟨f,hf⟩ := scalar_projection k₀ K
  let ℓ : k →ₗ[k₀] K →ₗ[k₀] k := ((LinearMap.lsmul k₀ k).comp f).flip
  let v : k ⊗[k₀] K →ₗ[k₀] k := TensorProduct.lift ℓ
  have h : v 1 = 1 := by
    rw [Algebra.TensorProduct.one_def]
    change f 1 • (1 : k) = 1
    rw [hf,one_smul]
  refine ⟨1,0,fun he => (one_ne_zero : (1 : k) ≠ 0) ?_⟩
  exact h.symm.trans ((congrArg v he).trans (map_zero v))

theorem amalgamation : Nonempty (Amalgam k₀ k K) := by
  letI := tensor_nontrivial k₀ k K
  obtain ⟨p,hp⟩ := Ideal.exists_maximal (k ⊗[k₀] K)
  letI : p.IsMaximal := hp
  let L := (k ⊗[k₀] K) ⧸ p
  letI : Field L := Ideal.Quotient.field p
  let l : k →ₐ[k₀] L := (Ideal.Quotient.mkₐ k₀ p).comp Algebra.TensorProduct.includeLeft
  let r : K →ₐ[k₀] L := (Ideal.Quotient.mkₐ k₀ p).comp Algebra.TensorProduct.includeRight
  exact ⟨⟨L,l.toRingHom,r.toRingHom,l.injective,r.injective,
    RingHom.ext (fun x => (l.commutes x).trans (r.commutes x).symm)⟩⟩

#print axioms amalgamation
end HigherReconstruction.ContactDescent

