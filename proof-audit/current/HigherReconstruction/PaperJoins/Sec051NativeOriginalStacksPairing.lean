import HigherReconstruction.PaperJoins.Sec051SameOriginalUnreducedLoc

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift.OriginalReductionPC
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
open Fibre Fibre.Frame Odd Odd.ExtTwo Odd.ExtTwo.Free ResidueDual IsLocalRing
universe u

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    {B D : Type u} [Ring B] [Algebra k B] [Ring D] [Algebra k D] [Algebra (O k) D]
    [IsScalarTower k (O k) D] {φ : Stable R M ≃ₐ[k] B} {Q : Parameter k B D}
    {H : Matlis.Hull.Witness k R} (l : Lift φ Q) (d : l.LocalDual H)

/-- The ordinary-algebra endomorphism acts on its original unreduced local
cohomology. The completed Ext² action is its contravariant realization on D;
the equation uses the actual Stacks isomorphism, not a new pairing hypothesis. -/
theorem completedDual_on_original (a b : Stable R M) (v : CompletedLD.Target φ Q)
    (z : Loc.H l.t (Stable R M)) :
    letI := reducedScalars φ Q
    d.duality
      (inducedCompleted R D (maximalIdeal R)
        ((LinearMap.mulLeft R (Q.q (φ b))).comp (LinearMap.mulRight R (Q.q (φ a)))) v)
      (originalLoc φ Q l z) =
    d.duality v (originalLoc φ Q l
      (Loc.onH l.t (Stable R M) ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) z)) := by
  letI := reducedScalars φ Q
  let u : Module.End R D :=
    (LinearMap.mulLeft R (Q.q (φ b))).comp (LinearMap.mulRight R (Q.q (φ a)))
  have first := congrArg (fun f : l.Hom H => f (originalLoc φ Q l z)) (d.natural u v)
  exact first.trans (congrArg (fun w => d.duality v w) (originalLoc_sandwich φ Q l a b z).symm)

/-- Read an arbitrary unreduced fraction. Only numerator x is projected, and
both outer multipliers remain on that same original algebra. -/
theorem completedDual_original_fraction (a b x : Stable R M) (v : CompletedLD.Target φ Q) (n : ℕ) :
    letI := reducedScalars φ Q
    d.duality
      (inducedCompleted R D (maximalIdeal R)
        ((LinearMap.mulLeft R (Q.q (φ b))).comp (LinearMap.mulRight R (Q.q (φ a)))) v)
      (originalLoc φ Q l (Loc.layer l.t (Stable R M) n x)) =
    d.duality v (Loc.layer l.t D n (Q.q (φ (b * x * a)))) := by
  letI := reducedScalars φ Q
  have hu : ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) x = b * x * a :=
    (mul_assoc b x a).symm
  refine (completedDual_on_original l d a b v (Loc.layer l.t (Stable R M) n x)).trans ?_
  rw [Loc.onH_layer, hu, originalLoc_layer]

#print axioms completedDual_on_original
#print axioms completedDual_original_fraction
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift.OriginalReductionPC
end
