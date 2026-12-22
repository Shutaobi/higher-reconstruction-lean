import HigherReconstruction.D5GeoOddOpposite

/-!
The degree-one Hom-cokernel on the actual free cover, not a vector
space of the right dimension. The two stable multiplications below
are pre- and post-composition on concrete lifts.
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

open Through

abbrev ExtOne := HomCoker M U.cover.i
def part : (U.syz →ₗ[R] M) →ₗ[R] U.ExtOne := (LinearMap.range (Through.restrict M U.cover.i)).mkQ

def extClasses (K : Type u) [Field K] [Algebra K S] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [IsScalarTower K S M] :
    Classes (F.chain K) U.ExtOne :=
  (U.turned U.opposite K).through
    ((Through.toCoker U.cover U.dual.dual_left M).restrictScalars K)

variable [Algebra K R] [Module K M] [IsScalarTower K R M] [IsScalarTower K S M]

theorem ext_apply (x : F.ZU K) :
    (U.extClasses K).q x=U.part (U.opposite.oddAct U (F.switchOdd x)) := rfl

theorem ext_left (z : F.ZE K) (x : F.ZU K) :
    (U.extClasses K).q (F.zEU z x) =
      U.part ((U.act z).comp (U.opposite.oddAct U (F.switchOdd x))) := by
  rw [ext_apply]
  exact congrArg U.part (U.opposite.oddAct_left U (rotate z) (F.switchOdd x))

theorem ext_right (x : F.ZU K) (z : F.ZE K) :
    (U.extClasses K).q (F.zUE x z) =
      U.part ((U.opposite.oddAct U (F.switchOdd x)).comp (U.opposite.act (rotate z))) := by
  rw [ext_apply]
  exact congrArg U.part (U.opposite.oddAct_right U (F.switchOdd x) (rotate z))

theorem part_surj : Function.Surjective U.part :=
  (LinearMap.range (Through.restrict M U.cover.i)).mkQ_surjective

theorem part_zero (a : U.syz →ₗ[R] M) :
    U.part a=0 ↔ ∃ b : (Fin n → R) →ₗ[R] M, b.comp U.cover.i=a := by
  unfold part
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
