import HigherReconstruction.D5GeoOddTorsion
import HigherReconstruction.D5GeoOddFrame

/-!
On the other side of Auslander–Reiten, we use the stable endomorphism
ring of ΩM itself. The dual quotient is constructed by rotation; for
every lifted endomorphism it agrees with the given parameter quotient.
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

def stableClass {R X : Type u} [CommRing R] [AddCommGroup X] [Module R X] (a : Module.End R X) :
    Stable R X := Ideal.Quotient.mk (freeIdeal R X) a

def dualMark : Stable R U.syz ≃ₐ[K] B := (U.shift K).symm.trans φ

def dualQ : Stable R U.syz →ₐ[K] D :=
  Q.q.comp (U.dualMark φ).toAlgHom

omit [IsLocalRing R] in
theorem dualQ_onto : Function.Surjective (U.dualQ φ Q) :=
  Q.onto.comp (U.dualMark φ).surjective

omit [IsLocalRing R] in
theorem dualQ_shift (x : Stable R M) :
    U.dualQ φ Q (U.shift K x)=Q.q (φ x) := by
  change Q.q (φ ((U.shift K).symm (U.shift K x)))=_
  rw [AlgEquiv.symm_apply_apply]

omit [IsLocalRing R] in
theorem dualQ_lift (a : Module.End R M)
    (g : Module.End R (Fin n → R)) (r : Module.End R U.syz)
    (proj : U.cover.p.comp g=a.comp U.cover.p) (inc : g.comp U.cover.i=U.cover.i.comp r) :
    U.dualQ φ Q (stableClass r) =
    Q.q (φ (Ideal.Quotient.mk (freeIdeal R M) a)) :=
  (congrArg (U.dualQ φ Q) (U.shift_lift (K:=K) a g r proj inc).symm).trans
    (U.dualQ_shift φ Q _)

theorem dualQ_kernel (t : R) (ht : t ∈ IsLocalRing.maximalIdeal R)
    (time : Q.q (φ (algebraMap R (Stable R M) t))=algebraMap (O K) D PowerSeries.X)
    (x : Stable R U.syz) :
    U.dualQ φ Q x=0 ↔ ∃ n : ℕ, Matlis.Killed ((IsLocalRing.maximalIdeal R)^n) x := by
  obtain ⟨y,rfl⟩ := (U.shift K).surjective x
  rw [U.dualQ_shift]
  exact (Ground.kernel φ Q t ht time y).trans (U.shift_torsion (K:=K) _ y).symm


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
