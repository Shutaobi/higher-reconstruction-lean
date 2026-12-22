import HigherReconstruction.D5GeoIWTorsion

/-!
The exact degree-one Auslander–Reiten citation for (M,ΩM).
The two tested actions are those of a representative in End(M)
and of a lift through the chosen free cover. Both pass to the
same marked reduced algebra via the already constructed dualQ.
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

open Matlis

structure ThreeSeven where
  iw : StableHom R M U.syz →ₗ[K] ExtTarget φ Q
  onto : Function.Surjective iw
  ker : ∀ x, iw x=0 → ∃ n, x ∈ layer (IsLocalRing.maximalIdeal R) (StableHom R M U.syz) n
  post : ∀ (a : Module.End R M) (g : Module.End R (Fin n → R)) (r : Module.End R U.syz),
    U.cover.p.comp g=a.comp U.cover.p → g.comp U.cover.i=U.cover.i.comp r →
    ∀ w : M →ₗ[R] U.syz, iw (descend (r.comp w)) =
      (extAction φ Q).left (U.dualQ φ Q (stableClass r)) (iw (descend w))
  pre : ∀ (a : Module.End R M) (g : Module.End R (Fin n → R)) (r : Module.End R U.syz),
    U.cover.p.comp g=a.comp U.cover.p → g.comp U.cover.i=U.cover.i.comp r →
    ∀ w : M →ₗ[R] U.syz, iw (descend (w.comp a)) =
      (extAction φ Q).right (iw (descend w)) (U.dualQ φ Q (stableClass r))

variable (I : U.ThreeSeven φ Q)

theorem iw_post (a : B) (v : StableHom R M U.syz) :
    I.iw ((U.stableActions ((U.even K).transport φ)).left a v) =
      (extAction φ Q).left (Q.q a) (I.iw v) := by
  obtain ⟨b,rfl⟩ := φ.surjective a
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨z,rfl⟩ := U.full K f
  obtain ⟨g,p,i⟩ := U.syz_lift z
  obtain ⟨w,rfl⟩ := allStable (T:=R) (A:=M) (X:=U.syz) v
  rw [U.stable_left φ _ w g _ p i,I.post _ g _ p i,U.dualQ_lift φ Q _ g _ p i]

theorem iw_pre (v : StableHom R M U.syz) (a : B) :
    I.iw ((U.stableActions ((U.even K).transport φ)).right v a) =
      (extAction φ Q).right (I.iw v) (Q.q a) := by
  obtain ⟨b,rfl⟩ := φ.surjective a
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨z,rfl⟩ := U.full K f
  obtain ⟨g,p,i⟩ := U.syz_lift z
  obtain ⟨w,rfl⟩ := allStable (T:=R) (A:=M) (X:=U.syz) v
  rw [U.stable_right φ,I.pre _ g _ p i,U.dualQ_lift φ Q _ g _ p i]


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
