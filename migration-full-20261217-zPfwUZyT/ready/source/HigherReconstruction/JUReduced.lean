import HigherReconstruction.JSAdic
import HigherReconstruction.IMLocal
import HigherReconstruction.PeifferStableIW

/-!
Use the original stable-endomorphism quotient and its specified mark.
Finiteness over k[[t]] does not replace finiteness over R.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
open Fibre Fibre.Frame Odd Odd.ExtTwo Odd.ExtTwo.Free ResidueDual IsLocalRing
universe u
set_option maxRecDepth 4800
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  {B D : Type u} [Ring B] [Algebra k B] [Ring D] [Algebra k D] [Algebra (O k) D]
  [IsScalarTower k (O k) D] (φ : Stable R M ≃ₐ[k] B) (Q : Parameter k B D)
  (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
  (H : Matlis.Hull.Witness k R)

namespace CompletedLD

omit [IsLocalRing R] in
theorem reduced_finite [IsNoetherianRing R] [Module.Finite R M] :
    letI := reducedScalars φ Q
    Module.Finite R D := by
  letI := reducedScalars φ Q
  letI : Module.Finite R (Stable R M) := Standard.stable_finite
  let q := Q.q.comp φ.toAlgHom
  have onto : Function.Surjective q := Q.onto.comp φ.surjective
  let w : Stable R M →ₗ[R] D :=
    { toFun := q
      map_add' := map_add q
      map_smul' := Ground.smul q onto }
  exact Module.Finite.of_surjective w onto

omit [IsLocalRing R] in
theorem target_finite [IsNoetherianRing R] [Module.Finite R M] :
    Module.Finite R (ExtTarget φ Q) := by
  letI := reducedScalars φ Q
  letI := reduced_finite φ Q
  exact finite_ext R D

abbrev Target := AdicCompletion (maximalIdeal R) (ExtTarget φ Q)

variable [IsNoetherianRing R] [Module.Finite R M] [IsAdicComplete (maximalIdeal R) R]

def compare : ExtTarget φ Q ≃ₗ[R] Target φ Q := by
  letI := reducedScalars φ Q
  letI := reduced_finite φ Q
  exact Odd.ExtTwo.Free.completion R D

theorem compare_of (v : ExtTarget φ Q) :
    compare φ Q v = AdicCompletion.of (maximalIdeal R) (ExtTarget φ Q) v := rfl

theorem compare_natural :
    letI := reducedScalars φ Q
    ∀ (g : Module.End R D) (v : ExtTarget φ Q),
      compare φ Q (inducedBy R D g v) =
        AdicCompletion.map (maximalIdeal R) (inducedBy R D g) (compare φ Q v) := by
  letI := reducedScalars φ Q
  intro g v
  exact (completed_square R D _ g v).symm

#print axioms reduced_finite
#print axioms target_finite
#print axioms compare
#print axioms compare_of
#print axioms compare_natural
end CompletedLD
end HigherReconstruction.PeifferBar.Adjoined.Modifying
