import HigherReconstruction.D5GeoOddBooth
import HigherReconstruction.D5GeoOddMixed

/-! The same action on the stable Hom and on the Ext cokernel. -/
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

open MF
variable {B : Type u} [Ring B] [Algebra K B] (P : F.Even K B)

def stableActions : FixedPhi.Actions K K B (StableHom R M U.syz) :=
  P.mixed (U.oddClasses U.opposite K)

def extActions : FixedPhi.Actions K K B U.ExtOne :=
  P.mixed (U.extClasses K)

theorem extStable_L (a : B) (x : U.ExtOne) :
    U.extStable (K:=K) ((U.extActions P).left a x) =
    (U.stableActions P).left a (U.extStable (K:=K) x) := by
  obtain ⟨z,rfl⟩ := P.classes.onto a
  obtain ⟨w,rfl⟩ := (U.extClasses K).onto x
  rw [extActions,stableActions,P.mixed_left,U.extStable_apply,U.extStable_apply,P.mixed_left]

theorem extStable_R (x : U.ExtOne) (a : B) :
    U.extStable (K:=K) ((U.extActions P).right x a) =
    (U.stableActions P).right (U.extStable (K:=K) x) a := by
  obtain ⟨z,rfl⟩ := P.classes.onto a
  obtain ⟨w,rfl⟩ := (U.extClasses K).onto x
  rw [extActions,stableActions,P.mixed_right,U.extStable_apply,U.extStable_apply,P.mixed_right]


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
