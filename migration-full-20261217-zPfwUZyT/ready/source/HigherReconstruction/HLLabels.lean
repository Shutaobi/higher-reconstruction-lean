import HigherReconstruction.HLMarked
import HigherReconstruction.HLIntertwine

/-!
# A single odd inverse pair tracks the named summands on the given factorization
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u
variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1200000


variable {ι : Type} [Finite ι] {A B C : ι → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]

namespace Frame
variable (U : Frame F M) [Algebra K S] [DecidableEq ι]

/-- The projectors are given only through their induced action on the
cokernel. Each summand has its own finite free presentation, not
necessarily a summand of the chosen matrix factorization. -/
theorem marked [∀ i, Module.Free R (C i)] [∀ i, Module.Finite R (C i)]
    (e : M ≃ₗ[R] (∀ i, A i)) (σ : Equiv.Perm ι)
    (p : ∀ i, Slice R (B i) (C i) (A i))
    (w : ∀ i, StablePair R (A (σ i)) (B i))
    (z : ι → F.ZE K)
    (hz : ∀ i v j, e (U.act (z i) v) j = if j=i then e v j else 0) :
    ∃ h, F.Marked z σ h :=
  U.marked_cover (StablePair.sumCover e p) (StablePair.reorder e σ w) z σ
    (StablePair.reindexed e σ w p (fun i => U.act (z i)) hz)

#print axioms marked
end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

