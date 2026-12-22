import HigherReconstruction.PaperJoins.Sec051NativeLocOrdinaryReduction
import HigherReconstruction.JXCite

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
open Fibre Fibre.Frame Odd Odd.ExtTwo Odd.ExtTwo.Free ResidueDual IsLocalRing

namespace CechSupport.Lift.OriginalReductionPC
universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    {B D : Type u} [Ring B] [Algebra k B] [Ring D] [Algebra k D] [Algebra (O k) D]
    [IsScalarTower k (O k) D] (φ : Stable R M ≃ₐ[k] B) (Q : Parameter k B D)

/-- The actual q∘φ with the R-structure chosen by reducedScalars, precisely
the linear map used locally in CompletedLD.reduced_finite. -/
def ordinaryMap :
    letI := reducedScalars φ Q
    Stable R M →ₗ[R] D := by
  letI := reducedScalars φ Q
  let q := Q.q.comp φ.toAlgHom
  have onto : Function.Surjective q := Q.onto.comp φ.surjective
  exact { toFun := q, map_add' := map_add q, map_smul' := Ground.smul q onto }

theorem ordinaryMap_onto :
    letI := reducedScalars φ Q
    Function.Surjective (ordinaryMap φ Q) := by
  letI := reducedScalars φ Q
  exact Q.onto.comp φ.surjective

theorem ordinaryKernel_finite :
    letI := reducedScalars φ Q
    Module.Finite k (LinearMap.ker (ordinaryMap φ Q)) := by
  letI := reducedScalars φ Q
  let I := LinearMap.ker (ordinaryMap φ Q)
  let J := LinearMap.ker Q.q.toLinearMap
  let i : I →ₗ[k] J :=
    (φ.toLinearMap.comp (I.subtype.restrictScalars k)).codRestrict J (fun x => x.property)
  letI : Module.Finite k J := Q.small
  exact Module.Finite.of_injective i fun x y h =>
    Subtype.ext (φ.injective (congrArg (fun z : J => (z.val : B)) h))

variable [IsLocalRing R] (l : Lift φ Q)

theorem ordinaryKernel_killed :
    letI := reducedScalars φ Q
    ∀ x : Stable R M, ordinaryMap φ Q x = 0 → ∃ n : ℕ, l.t^n • x = 0 := by
  letI := reducedScalars φ Q
  let I := LinearMap.ker (ordinaryMap φ Q)
  letI : Module.Finite k I := ordinaryKernel_finite φ Q
  obtain ⟨n,hn⟩ := Series.finite_nil k (V:=I) (maximalIdeal R) (maximalIdeal_le_jacobson ⊥)
  intro x hx
  exact ⟨n,congrArg (fun z : I => (z.val : Stable R M))
    (hn ⟨x,hx⟩ (l.t^n) (Ideal.pow_mem_pow l.mem n))⟩

/-- Actual unreduced stable algebra on the left, actual reduced scalar
module on the right. This is not an identification of two coefficient rings. -/
def originalLoc :
    letI := reducedScalars φ Q
    Loc.H l.t (Stable R M) ≃ₗ[R] Loc.H l.t D := by
  letI := reducedScalars φ Q
  exact Loc.OriginalReductionPC.equivH l.t (ordinaryMap φ Q)
    (ordinaryMap_onto φ Q) (ordinaryKernel_killed φ Q l)

theorem originalLoc_layer (n : ℕ) (x : Stable R M) :
    letI := reducedScalars φ Q
    originalLoc φ Q l (Loc.layer l.t (Stable R M) n x) = Loc.layer l.t D n (Q.q (φ x)) := by
  letI := reducedScalars φ Q
  exact Loc.OriginalReductionPC.mapH_layer l.t (ordinaryMap φ Q) n x

theorem originalLoc_sandwich (a b : Stable R M) (z : Loc.H l.t (Stable R M)) :
    letI := reducedScalars φ Q
    originalLoc φ Q l
      (Loc.onH l.t (Stable R M) ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) z) =
      Loc.onH l.t D ((LinearMap.mulLeft R (Q.q (φ b))).comp (LinearMap.mulRight R (Q.q (φ a))))
        (originalLoc φ Q l z) := by
  letI := reducedScalars φ Q
  apply Loc.OriginalReductionPC.mapH_square l.t (ordinaryMap φ Q)
  apply LinearMap.ext
  intro x
  change Q.q (φ (b * (x * a))) = Q.q (φ b) * (Q.q (φ x) * Q.q (φ a))
  simp only [map_mul]

#print axioms ordinaryKernel_killed
#print axioms originalLoc_layer
#print axioms originalLoc_sandwich
end CechSupport.Lift.OriginalReductionPC
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
