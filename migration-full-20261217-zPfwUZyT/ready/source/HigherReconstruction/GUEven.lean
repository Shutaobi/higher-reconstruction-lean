import HigherReconstruction.GTSurface
import HigherReconstruction.D5GeoMFEven

/-!
# The concrete stable quotient in the even-algebra API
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



namespace Frame
variable (U : Frame F M)

def even (K : Type u) [Field K] [Algebra K S] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [IsScalarTower K S M] : F.Even K (Stable R M) where
  classes := U.classes K
  one := U.classes_one
  mul := U.classes_mul

variable [Algebra K S] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [IsScalarTower K S M]

theorem even_q (x : F.ZE K) :
    (U.even K).classes.q x = Ideal.Quotient.mk (freeIdeal R M) (U.act x) := rfl

theorem even_time {T : Type u} [CommRing T] [Algebra K T] (D : Disk K S T) :
    (U.even K).classes.q ((F.times D).flip.cycles (F.unity K)) =
      algebraMap R (Stable R M) (algebraMap S R D.t) := U.classes_time D

theorem even_times {T : Type u} [CommRing T] [Algebra K T] (D : Disk K S T)
    (x : F.ZE K) :
    (U.even K).classes.q ((F.times D).flip.cycles x) =
      algebraMap R (Stable R M) (algebraMap S R D.t) * (U.even K).classes.q x :=
  U.classes_times D x

#print axioms even
#print axioms even_time
#print axioms even_times
end Frame

namespace MF
attribute [local instance] scalars

def cokerEven (B : MF S f m n) (K : Type u) [Field K] [Algebra K S]
    (regular : Function.Injective (f * ·)) :
    B.Even K (Stable (RingOf f) B.Coker) :=
  (B.frame regular).even K

#print axioms cokerEven
end MF

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

