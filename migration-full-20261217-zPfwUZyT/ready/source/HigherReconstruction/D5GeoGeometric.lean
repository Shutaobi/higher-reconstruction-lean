import HigherReconstruction.D5GeoCompletedOutput

/-!
# From the universal tilting algebra to the actual stable algebra

No derived equivalence of arbitrary complete local rings is assumed.
The compatibility maps are on the first pullback, not on the completed
rings, and the flatness of the second map is proved for this family.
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


set_option maxHeartbeats 840000 in
theorem ordinary
    (marked : algebraMap (Cartan K) (Base K) = parameter c)
    (h : Augmented i.toLinearMap d₀ d) (bound : Bounded M)
    (terms : ∀ n, Module.Flat (Cartan K) (M n)) (compat : Compatible (Base K) i d₀ d j g₀ g)
    (del : QuotientBy q e) (eq : ∀ z, p z = base (Base K) q z) :
    (algebraMap (Cartan K) (Base K) ∘ universalMoment = Weyl.momentE (Weyl.diskArc c)) ∧
    Result K (M:=fun n => (Base K) ⊗[(Cartan K)] M n)
      (Local.readSection c) j g₀ g p (vertex (Cartan K) (Base K) e) := by
  obtain ⟨hp,_,ac,delete⟩ := pullback (K:=K) (M:=M) (i:=i) (d₀:=d₀) (d:=d)
    (j:=j) (g₀:=g₀) (g:=g) c marked h bound terms compat del eq
  exact ⟨hp,completed_output (K:=K) (M:=fun n => (Base K) ⊗[(Cartan K)] M n)
    (j:=j) (g₀:=g₀) (g:=g) (p:=p)
    (Local.readSection c) ac delete (Local.pair c) (Local.read_y c) (Local.read_z c)⟩

end
end Affine

end HigherReconstruction.D5Contact.Formal.Geometry
