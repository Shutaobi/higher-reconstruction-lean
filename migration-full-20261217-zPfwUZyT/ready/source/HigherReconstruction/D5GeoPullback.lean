import HigherReconstruction.D5GeoMarked
import HigherReconstruction.D5GeoCechRebase
import HigherReconstruction.D5GeoVertexChange

/-!
# Čech and extending-vertex base change on the actual two rings

The first scalar action is the marked Cartan arc. The second is the
specific flat morphism proved via its jets. The intermediate compatible
(Surface c)-actions are the actions on cochains of the affine target.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Affine
open Cech BalancedModel Delete
open scoped TensorProduct
open GenericDoubleRoot
universe u

variable {K : Type u} [Field K] [CharZero K] (c : K)

section

variable [Algebra (Cartan K) (Base K)]
  {Λ E A : Type u} [Ring Λ] [Ring E] [Ring A]
  [Algebra (Cartan K) Λ] [Algebra (Cartan K) E] [Algebra (Cartan K) A]
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module (Cartan K) (M n)]
  [Algebra (Surface c) ((Base K) ⊗[(Cartan K)] Λ)] [Algebra (Surface c) ((Base K) ⊗[(Cartan K)] E)] [∀ n, Module (Surface c) ((Base K) ⊗[(Cartan K)] M n)]
  [Algebra (Surface c) ((Base K) ⊗[(Cartan K)] A)]
  {i : Λ →ₐ[(Cartan K)] E} {d₀ : E →ₗ[(Cartan K)] M 0} {d : ∀ n, M n →ₗ[(Cartan K)] M (n+1)}
  {j : ((Base K) ⊗[(Cartan K)] Λ) →ₐ[(Surface c)] ((Base K) ⊗[(Cartan K)] E)}
  {g₀ : ((Base K) ⊗[(Cartan K)] E) →ₗ[(Surface c)] ((Base K) ⊗[(Cartan K)] M 0)}
  {g : ∀ n, ((Base K) ⊗[(Cartan K)] M n) →ₗ[(Surface c)] ((Base K) ⊗[(Cartan K)] M (n+1))}
  {q : Λ →ₐ[(Cartan K)] A} {e : Λ} {p : ((Base K) ⊗[(Cartan K)] Λ) →ₐ[(Surface c)] ((Base K) ⊗[(Cartan K)] A)}

set_option maxHeartbeats 800000 in
theorem pullback
    (marked : algebraMap (Cartan K) (Base K) = parameter c)
    (h : Augmented i.toLinearMap d₀ d) (bound : Bounded M)
    (terms : ∀ n, Module.Flat (Cartan K) (M n)) (compat : Compatible (Base K) i d₀ d j g₀ g)
    (del : QuotientBy q e) (eq : ∀ z, p z = base (Base K) q z) :
    (algebraMap (Cartan K) (Base K) ∘ universalMoment = Weyl.momentE (Weyl.diskArc c)) ∧
    Augmented (M:=fun n => (Base K) ⊗[(Cartan K)] M n) j.toLinearMap g₀ g ∧
    Completed (M:=fun n => (Base K) ⊗[(Cartan K)] M n) (Local.BaseRing c) j g₀ g ∧
    QuotientBy (base (Local.BaseRing c) p) (vertex (Surface c) (Local.BaseRing c) (vertex (Cartan K) (Base K) e)) := by
  letI := flat c
  refine ⟨by rw [marked];exact on_moment c,?_,?_,Delete.twice (Base K) (Local.BaseRing c) del eq⟩
  · exact recast (B:=(Cartan K)) (D:=(Surface c)) (M:=M) (i:=i) (d₀:=d₀) (d:=d)
      (j:=j) (g₀:=g₀) (g:=g) (Base K) h bound terms compat
  · exact Cech.twice (B:=(Cartan K)) (D:=(Surface c)) (M:=M) (i:=i) (d₀:=d₀) (d:=d)
      (j:=j) (g₀:=g₀) (g:=g) (Base K) h bound terms compat (Local.BaseRing c)

end
end Affine

end HigherReconstruction.D5Contact.Formal.Geometry
