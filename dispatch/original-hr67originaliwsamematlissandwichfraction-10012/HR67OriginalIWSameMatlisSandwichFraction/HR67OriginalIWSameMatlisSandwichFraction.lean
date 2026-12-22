import HigherReconstruction.JXCite

/-! A single real fraction read of the two-sided action on the same
completed Ext² and the same Matlis hull. Apply the named local-duality
naturality to b(·)a; the denominator remains the original t^n. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
  Fibre Fibre.Frame Odd Odd.ExtTwo Odd.ExtTwo.Free ResidueDual IsLocalRing
universe u

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  {B D : Type u} [Ring B] [Algebra k B] [Ring D] [Algebra k D] [Algebra (O k) D]
  [IsScalarTower k (O k) D] {φ : Stable R M ≃ₐ[k] B} {Q : Parameter k B D}
  {H : Matlis.Hull.Witness k R} (l : Lift φ Q) (d : l.LocalDual H)

theorem nativeIWSameMatlisSandwichFraction (a b : D) (v : CompletedLD.Target φ Q) :
    letI := reducedScalars φ Q
    ∀ (n : ℕ) (x : D),
      d.duality
        (inducedCompleted R D (maximalIdeal R)
          ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) v)
        (Loc.layer l.t D n x) =
      d.duality v (Loc.layer l.t D n (b * x * a)) := by
  letI := reducedScalars φ Q
  intro n x
  let u : Module.End R D := (LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)
  have hu : u x = b * x * a := by
    change b * (x * a) = (b * x) * a
    exact (mul_assoc b x a).symm
  refine (congrArg (fun f : l.Hom H => f (Loc.layer l.t D n x)) (d.natural u v)).trans ?_
  change d.duality v (Loc.onH l.t D u (Loc.layer l.t D n x)) =
    d.duality v (Loc.layer l.t D n (b * x * a))
  rw [Loc.onH_layer, hu]

#print axioms nativeIWSameMatlisSandwichFraction
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift
