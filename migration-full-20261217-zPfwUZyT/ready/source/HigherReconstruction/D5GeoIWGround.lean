import HigherReconstruction.D5GeoExtTwoMarked
import HigherReconstruction.D5GeoOddFrame
import HigherReconstruction.D5GeoOddDual

/-!
The reduced algebra is an R-algebra via precisely the marked quotient.
Its Ext² target uses this structure, not an arbitrary scalar restriction.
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

abbrev reducedScalars : Algebra R D :=
  Ground.scalar (Q.q.comp φ.toAlgHom) (Q.onto.comp φ.surjective) R

abbrev reducedTower : letI := reducedScalars φ Q; IsScalarTower K R D :=
  Ground.tower (T:=R) (Q.q.comp φ.toAlgHom) (Q.onto.comp φ.surjective)

abbrev ExtTarget := letI := reducedScalars φ Q; ExtTwo.Free.Ext R D

def extAction : FixedPhi.Actions K K D (ExtTarget φ Q) := by
  letI := reducedScalars φ Q
  letI := reducedTower φ Q
  exact ExtTwo.Free.action (K:=K) R D

omit [IsLocalRing R] in
theorem reduced_on_shift (a : R) :
    letI := reducedScalars φ Q
    algebraMap R D a = U.dualQ φ Q (algebraMap R (Stable R U.syz) a) := by
  letI := reducedScalars φ Q
  rw [← U.shift_scalar (K:=K), U.dualQ_shift]
  rfl

omit [IsLocalRing R] in
theorem extAction_pair (a b : D) (v : ExtTarget φ Q) :
    letI := reducedScalars φ Q
    (extAction φ Q).left a ((extAction φ Q).right v b) =
      ExtTwo.Free.inducedBy R D ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) v := by
  letI := reducedScalars φ Q
  letI := reducedTower φ Q
  exact ExtTwo.Free.action_pair (K:=K) R D a b v


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
