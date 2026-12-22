import HigherReconstruction.JUSpace

/-!
Naturality for left multiplication includes the entire central action of R,
even when the original displayed isomorphism is only k-linear.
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
theorem scalar_ext (r : R) :
    letI := reducedScalars φ Q
    ∀ v : ExtTarget φ Q,
      inducedBy R D (LinearMap.mulLeft R (algebraMap R D r)) v = r • v := by
  letI := reducedScalars φ Q
  intro v
  have e : LinearMap.mulLeft R (algebraMap R D r) = r • (LinearMap.id : Module.End R D) :=
    LinearMap.ext fun a => (Algebra.smul_def r a).symm
  rw [e,inducedBy,contra_smul,contra_id]

theorem scalar_cech (r : R) :
    letI := reducedScalars φ Q
    ∀ h : (supportChart φ Q res).H,
      (supportChart φ Q res).lhs (algebraMap R D r) h =
        @SMul.smul (supportChart φ Q res).T (supportChart φ Q res).H _ r h := by
  letI := reducedScalars φ Q
  intro h
  rfl

end CompletedLD

namespace LD
open CompletedLD
attribute [local instance] dualModule dualTower
variable {φ Q res H} (d : LD φ Q res H)

theorem scalar (r : R) (v : ExtTarget φ Q) :
    d.duality (r • v) = r • d.duality v := by
  letI := reducedScalars φ Q
  rw [←scalar_ext φ Q r v,d.left]
  apply LinearMap.ext
  intro h
  rw [LinearMap.comp_apply,scalar_cech φ Q res]
  let c : (supportChart φ Q res).T := r
  exact (d.duality v).map_smul c h

def linear : ExtTarget φ Q ≃ₗ[R] Dual φ Q res H where
  toFun := d.duality
  invFun := d.duality.symm
  left_inv := d.duality.left_inv
  right_inv := d.duality.right_inv
  map_add' := map_add d.duality
  map_smul' := d.scalar

theorem linear_apply (v : ExtTarget φ Q) : d.linear v = d.duality v := rfl

#print axioms scalar_ext
#print axioms scalar_cech
#print axioms scalar
#print axioms linear
#print axioms linear_apply
end LD
end HigherReconstruction.PeifferBar.Adjoined.Modifying
