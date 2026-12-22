import HigherReconstruction.GVKernel
import HigherReconstruction.GVCompare
import HigherReconstruction.GTAction

/-!
# The stable isomorphism with any first syzygy suffices, independently of the presentation
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u
variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1200000

variable {f : S}

variable {N : Type u} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]



/-- Stable self-syzygy with no chosen presentation or factorization. -/
def SyzygyFixed (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  ∃ (N P : Type u) (_ : AddCommGroup N) (_ : Module R N)
    (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Free R P) (_ : Module.Finite R P),
    Nonempty (Slice R N P M) ∧ Nonempty (StablePair R M N)

namespace Frame
variable (U : Frame F M)

include U in
theorem odd_unit (K : Type u) [Field K] [Algebra K S] (x : SyzygyFixed R M) :
    Nonempty (F.Shift K) := by
  obtain ⟨N,P,gN,mN,gP,mP,free,finite,⟨e⟩,⟨a⟩⟩ := x
  obtain ⟨b⟩ := StablePair.kernels e U.cover
  let c := a.trans b
  exact U.shifted U.opposite K c.a c.b c.ba c.ab

#print axioms odd_unit
end Frame

namespace MF
attribute [local instance] scalars
variable (B : MF S f m n)

theorem coker_shift (K : Type u) [Field K] [Algebra K S]
    (reg : Function.Injective (f * ·)) (x : SyzygyFixed (RingOf f) B.Coker) :
    Nonempty (B.Shift K) := (B.frame reg).odd_unit K x

theorem shift_untag (K : Type u) [Field K] [Algebra K S] {g : S}
    (e : f = g) (x : Nonempty ((B.retag e).Shift K)) : Nonempty (B.Shift K) := by
  obtain ⟨a,b,ab,ba⟩ := x
  exact ⟨⟨a,b,ab,ba⟩⟩

#print axioms coker_shift
#print axioms shift_untag
end MF

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

