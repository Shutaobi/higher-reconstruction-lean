import HigherReconstruction.D5GeoIWGround

/-! The reduced right-hand module in IW 3.1 uses the actual R action.
Bundle the existing marked syzygy quotient as an R-algebra map,
using the scalar identity on that same original factorization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity ResidueDual
universe u

variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
  (U : Frame F M) [Algebra K S] [Algebra K R] [Module K M]
  [IsScalarTower K R M] [IsScalarTower K S M] [IsScalarTower K S R]
  {B D : Type u} [Ring B] [Algebra K B] [Ring D] [Algebra K D] [Algebra (O K) D]
  [IsScalarTower K (O K) D] (φ : Stable R M ≃ₐ[K] B) (Q : Parameter K B D)

def nativeIWDualQOverBase :
    letI := reducedScalars φ Q
    Stable R U.syz →ₐ[R] D := by
  letI := reducedScalars φ Q
  refine { toRingHom := (U.dualQ φ Q).toRingHom, commutes' := ?_ }
  intro a
  exact (U.reduced_on_shift φ Q a).symm

theorem nativeIWDualQOverBase_apply (x : Stable R U.syz) :
    letI := reducedScalars φ Q
    (nativeIWDualQOverBase U φ Q).toRingHom.toFun x = U.dualQ φ Q x := rfl

#print axioms nativeIWDualQOverBase
#print axioms nativeIWDualQOverBase_apply
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
