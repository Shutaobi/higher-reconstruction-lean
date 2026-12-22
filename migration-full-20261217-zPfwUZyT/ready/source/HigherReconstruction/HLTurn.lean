import HigherReconstruction.GVKernel
import HigherReconstruction.HLLift

/-!
# Both even components induce the actual syzygy action
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u
variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1200000



namespace MF
variable (B : MF S h.w m n) [Algebra K S]

def switchEven (z : B.ZE K) : B.turn.ZE K :=
  ⟨z.val.swap,congrArg Prod.swap (B.e_z z)⟩
#print axioms switchEven
end MF

namespace Frame
variable (U : Frame F M) [Algebra K S]

theorem induces (z : F.ZE K) :
    StablePair.Induces U.cover (U.act z) (U.opposite.act (F.switchEven z)) := by
  obtain ⟨v,hv⟩ := h.down ((h.reduced n).comp z.val.1)
  have a (y) : v (h.reduced n y) = h.reduced n (z.val.1 y) := hv y
  refine ⟨v,?_,?_⟩
  · intro y
    obtain ⟨w,rfl⟩ := h.surj n y
    change U.dual.p _ = U.act z (U.dual.p _)
    rw [a,U.dual.pp,U.dual.pp,U.act_on]
  · intro y
    obtain ⟨x,rfl⟩ := U.opposite.e.onto y
    rw [U.opposite.act_on]
    change U.dual.a (h.reduced m (z.val.2 x)) = v (U.dual.a (h.reduced m x))
    have b (w) : U.dual.a (h.reduced m w) = h.reduced n (F.d₁ w) := U.dual.aa w
    rw [b,b,a,commute]

#print axioms induces
end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

