import HigherReconstruction.D5GeoFreePiece
/-! A basic marked affine D₅ frame forbids a hidden extra free summand
in M, not just freeness of M. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Moment
namespace Transfer
namespace Restriction
open Summands FiniteQuotient
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
set_option maxHeartbeats 850000

def completeFrame {Γ : Type u} [Ring Γ] (e : Option V → Γ) : Prop :=
  e none + (e (some 0)+e (some 1)+e (some 2)+e (some 3)+e (some 4)) = 1

/-- If an extra free line existed, its two splitting maps, tested on
the five projections, would write 1 as a sum of five nonunits. -/
theorem no_free_column [IsLocalRing R] {Γ : Type u} [Ring Γ]
    {e : Option V → Γ} (frame : Basic e) (all : completeFrame e)
    (φ : Γ ≃+* Module.End R (R × M))
    (mark : φ (e none) = (Standard.C R M).e) :
    IsEmpty (Corner R M) := by
  refine ⟨fun q => ?_⟩
  let p := q.p.comp (LinearMap.snd R R M)
  let z : R × M := (0,q.j 1)
  have h (i : V) : p (φ (e (some i)) z) ∈ IsLocalRing.maximalIdeal R :=
    coefficient_nonunit frame φ mark i p z
  have hz : p (φ (e none) z) = 0 := by
    rw [mark]
    change q.p 0 = _
    rw [map_zero]
  have hu := congrArg (fun v => p (φ v z)) all
  simp only [map_add,LinearMap.add_apply,map_one,Module.End.one_apply,hz,zero_add] at hu
  have one : p z = 1 := q.split 1
  have cover : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [← one,← hu]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (h 0) (h 1))
      (h 2)) (h 3)) (h 4)
  exact (show ¬ IsUnit (1 : R) from cover) isUnit_one

end Restriction
end Transfer
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
