import HigherReconstruction.D5GeoIWGround

/-!
The fixed local duality input: H¹ of this Čech chart, with its two
multiplication maps. Naturality is requested only for multiplication
by elements of D, tested by double lifts on ordinary free resolutions.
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

open Matlis ExtTwo ExtTwo.Free

structure LocalDuality where
  E : Type u
  [addE : AddCommGroup E]
  [vecE : Module K E]
  [baseE : Module (supportChart φ Q res).T E]
  [towerE : IsScalarTower K (supportChart φ Q res).T E]
  [injectiveE : Module.Injective (supportChart φ Q res).T E]
  seed : Seed K (IsLocalRing.maximalIdeal (supportChart φ Q res).T) E
  ld : ExtTarget φ Q ≃ₗ[K] ((supportChart φ Q res).H →ₗ[(supportChart φ Q res).T] E)
  rightMul : letI := reducedScalars φ Q
             ∀ (a : D) (z : Module.End R (s₂ R D)),
               Twice (step R D) (step R (ExtTwo.Free.syz R D)) (LinearMap.mulRight R a) z →
               ∀ x : s₂ R D →ₗ[R] R, ld (cl (step R (ExtTwo.Free.syz R D)) (x.comp z)) =
                 (ld (cl (step R (ExtTwo.Free.syz R D)) x)).comp ((supportChart φ Q res).rhs a)
  leftMul : letI := reducedScalars φ Q
            ∀ (a : D) (z : Module.End R (s₂ R D)),
              Twice (step R D) (step R (ExtTwo.Free.syz R D)) (LinearMap.mulLeft R a) z →
              ∀ x : s₂ R D →ₗ[R] R, ld (cl (step R (ExtTwo.Free.syz R D)) (x.comp z)) =
                (ld (cl (step R (ExtTwo.Free.syz R D)) x)).comp ((supportChart φ Q res).lhs a)

attribute [instance] LocalDuality.addE LocalDuality.vecE LocalDuality.baseE
  LocalDuality.towerE LocalDuality.injectiveE

variable (J : LocalDuality φ Q res)

theorem ld_left (a : D) (v : ExtTarget φ Q) :
    J.ld ((extAction φ Q).left a v) = (J.ld v).comp ((supportChart φ Q res).rhs a) := by
  letI := reducedScalars φ Q
  letI := reducedTower φ Q
  obtain ⟨x,rfl⟩ := cl_onto (step R (ExtTwo.Free.syz R D)) v
  obtain ⟨z,hz⟩ := twice (step R D) (step R (ExtTwo.Free.syz R D)) (LinearMap.mulRight R a)
  exact (congrArg J.ld (action_left (K:=K) R D hz x)).trans (J.rightMul a z hz x)

theorem ld_right (v : ExtTarget φ Q) (a : D) :
    J.ld ((extAction φ Q).right v a) = (J.ld v).comp ((supportChart φ Q res).lhs a) := by
  letI := reducedScalars φ Q
  letI := reducedTower φ Q
  obtain ⟨x,rfl⟩ := cl_onto (step R (ExtTwo.Free.syz R D)) v
  obtain ⟨z,hz⟩ := twice (step R D) (step R (ExtTwo.Free.syz R D)) (LinearMap.mulLeft R a)
  exact (congrArg J.ld (action_right (K:=K) R D hz x)).trans (J.leftMul a z hz x)


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
