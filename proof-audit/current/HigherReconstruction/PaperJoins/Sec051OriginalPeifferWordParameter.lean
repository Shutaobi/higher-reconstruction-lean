import HigherReconstruction.PaperJoins.Sec051NativePeifferKernelIWUnary
import HigherReconstruction.PeifferOrbitReindex

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic Parity Through
open HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.PeifferBar.Adjoined.OriginalFullMixedPC
open HigherReconstruction.PeifferBar.Adjoined.Modifying
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
open ResidueDual
universe u
variable {K R M : Type u} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    {B D : Type u} [Ring B] [Algebra K B] [Ring D] [Algebra K D]
    [Algebra (O K) D] [IsScalarTower K (O K) D]
    (φ : Stable R M ≃ₐ[K] B) (Q : Parameter K B D)

/-- Reindex the genuine quotient Q along the actual ordinary marking of
the original word model. The geometric reduced algebra D is not changed. -/
def originalWordParameter : Parameter K ((Standard.C R M).A K) D :=
  Q.reindex (φ.symm.trans (Standard.actual (T:=R) (M:=M) K))

theorem originalActualClip (c : Module.End R (R × M)) :
    Standard.actual (T:=R) (M:=M) K (Ideal.Quotient.mk (freeIdeal R M) (Standard.clip c)) =
      wordH0Quotient (ordinaryData K R M) c := by
  rw [Standard.actual_mk]
  exact (Standard.toA_push (q:=wordH0Quotient (ordinaryData K R M))
    (h:=(ordinaryData K R M).words.quotientBy) (Standard.clip c)).symm.trans
      (Standard.toA_clip (q:=wordH0Quotient (ordinaryData K R M))
        (h:=(ordinaryData K R M).words.quotientBy) c)

theorem wordParameter_lift (sec : (balanced (ordinaryData K R M)).Choice)
    (a : (Standard.C R M).A K) :
    originalLiftLabel (K:=K) (R:=R) (M:=M) (B:=B) (D:=D) φ Q (sec.σ a) =
      (originalWordParameter (K:=K) (R:=R) (M:=M) (B:=B) (D:=D) φ Q).q a := by
  let a₀ : Stable R M ≃ₐ[K] ((Standard.C R M).A K) := Standard.actual (T:=R) (M:=M) K
  let x : Stable R M := Ideal.Quotient.mk (freeIdeal R M) (Standard.clip (sec.σ a))
  have hx : a₀ x = a :=
    (originalActualClip (K:=K) (R:=R) (M:=M) (sec.σ a)).trans (sec.lift a)
  have hx' : x = a₀.symm a := a₀.injective (hx.trans (a₀.apply_symm_apply a).symm)
  change Q.q (φ x) = Q.q (φ (a₀.symm a))
  exact congrArg (fun y : Stable R M => Q.q (φ y)) hx'

#check @originalWordParameter
#check @originalActualClip
#check @wordParameter_lift
#print axioms originalWordParameter
#print axioms originalActualClip
#print axioms wordParameter_lift
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
end
