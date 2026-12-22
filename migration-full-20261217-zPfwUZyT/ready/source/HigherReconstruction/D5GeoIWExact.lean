import HigherReconstruction.D5GeoIWSpecial

/-!
AR provides a quotient comparison, not injectivity. The torsion
calculation kills exactly its kernel. The formula below checks that
the assembled input still uses that very comparison.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u

variable {K S R M N : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1100000

namespace Frame
variable (U : Frame F M) (V : Frame F.turn N) [Algebra K S]
variable [Algebra K R] [Module K M] [IsScalarTower K R M] [IsScalarTower K S M]

variable [IsScalarTower K S R]
open Through

open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
open MF
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 980000
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

variable {B : Type u} [Ring B] [Algebra K B]
    {A L : AlgebraDG K} (P : F.Even K B) (g : Graded (Roll.L K F) L)

open ResidueDual Odd
variable {D : Type u} [Ring D] [Algebra K D] [Algebra (O K) D] [IsScalarTower K (O K) D]
    (φ : Stable R M ≃ₐ[K] B) (Q : Parameter K B D)
    [IsLocalRing R] (res : Function.Surjective (algebraMap K (R ⧸ IsLocalRing.maximalIdeal R)))

set_option maxRecDepth 4500
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 110000

variable (f : U.FourThree) (i : U.ThreeSeven φ Q)

include f in
theorem iw_injective : Function.Injective i.iw := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,hn⟩ := i.ker x hx
  exact U.stable_torsion φ f n x hn

def iwEquiv : StableHom R M U.syz ≃ₗ[K] ExtTarget φ Q :=
  LinearEquiv.ofBijective i.iw ⟨U.iw_injective φ Q f i,i.onto⟩

theorem iwEquiv_pair (a b : B) (v : StableHom R M U.syz) :
    letI := reducedScalars φ Q
    let Y := U.stableActions ((U.even K).transport φ)
    U.iwEquiv φ Q f i (Y.left a (Y.right v b)) =
      ExtTwo.Free.inducedBy R D
        ((LinearMap.mulLeft R (Q.q b)).comp (LinearMap.mulRight R (Q.q a)))
        (U.iwEquiv φ Q f i v) :=
  U.paired φ Q i a b v

theorem actual_target (h : U.ReducedDual φ Q)
    (ar : U.AR φ Q) (du : LocalDuality φ Q res) :
    (U.byCitations φ Q res f h ar du).D = ExtTarget φ Q := rfl

theorem actual_map (h : U.ReducedDual φ Q)
    (ar : U.AR φ Q) (du : LocalDuality φ Q res) (x : StableHom R M U.syz) :
    (U.byCitations φ Q res f h ar du).iw x = U.iwEquiv φ Q f (ar h) x := rfl


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
