import HigherReconstruction.HOIdentity

/-!
# A test for the identity action using a single matrix factorization
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u
variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1200000



open McKay IsLocalRing
attribute [local instance] MF.scalars

variable {f : S} {V : Type} {A : V → Type u} [∀ i, AddCommGroup (A i)]

namespace MF
variable (B : MF S f m n) (reg : Function.Injective (f * ·))

include reg in
theorem depth_coker {x y : RingOf f} (p : FibreLift.Pair x y (RingOf f)) :
    Module.Finite (RingOf f) B.Coker ∧ Depth.Weak B.Coker [y,x] := by
  let U := B.frame reg
  letI : Module.Finite (RingOf f) B.Coker := Module.Finite.of_surjective U.dual.p U.dual.onto
  let c : Cycle (RingOf f) U.syz :=
    { B := B.Coker
      m := n
      n := m
      p := U.dual.right
      q := U.dual.left }
  exact ⟨inferInstance,c.depth p⟩

include reg in
theorem test_identity [Algebra K S] [IsLocalRing (RingOf f)]
    [∀ i, Module (RingOf f) (A i)] (a : Classification (RingOf f) A)
    (h : Action (RingOf f) A 1) {x y : RingOf f} (p : FibreLift.Pair x y (RingOf f))
    (hx : x ∈ maximalIdeal (RingOf f)) (hy : y ∈ maximalIdeal (RingOf f)) :
    Nonempty (B.Shift K) := by
  obtain ⟨_,d⟩ := B.depth_coker reg p
  exact B.coker_shift K reg (all_self a h d hx hy)

#print axioms depth_coker
#print axioms test_identity
end MF

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

