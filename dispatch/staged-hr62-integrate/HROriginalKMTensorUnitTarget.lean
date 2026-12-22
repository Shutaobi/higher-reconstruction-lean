import HROriginalKMTensorUniversalTools

/-! The elementary identity-target tensor and its prescribed maps.
Work with abstract dictionaries so the actual adic target is just a
specialization, not an extra inferred scalar-tower assumption. -/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorUnitTarget

open HROriginalKMTensorUniversalTools
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

private theorem tensorUnit_scalar :
    (RingHom.id S).comp (algebraMap R S) = (algebraMap R S).comp (algebraMap R R) := by
  apply RingHom.ext
  intro x
  rfl

def tensorUnitToBase : S ⊗[R] R →+* S :=
  tensorRingLift R S R (RingHom.id S) (algebraMap R S) (tensorUnit_scalar R S)

theorem tensorUnitToBase_reads_left (x : S) :
    tensorUnitToBase R S (tensorLeftRing R S R x) = x :=
  DFunLike.congr_fun (tensorRingLift_left R S R (RingHom.id S) (algebraMap R S) (tensorUnit_scalar R S)) x

theorem tensorUnitToBase_reads_right (x : R) :
    tensorUnitToBase R S (tensorRightRing R S R x) = algebraMap R S x :=
  DFunLike.congr_fun (tensorRingLift_right R S R (RingHom.id S) (algebraMap R S) (tensorUnit_scalar R S)) x

private theorem tensorUnit_base_inverse :
    (tensorUnitToBase R S).comp (tensorLeftRing R S R) = RingHom.id S :=
  RingHom.ext (tensorUnitToBase_reads_left R S)

private theorem tensorUnit_tensor_inverse :
    (tensorLeftRing R S R).comp (tensorUnitToBase R S) = RingHom.id (S ⊗[R] R) := by
  apply tensorRingHom_ext R S R
  · apply RingHom.ext
    intro x
    change tensorLeftRing R S R (tensorUnitToBase R S (tensorLeftRing R S R x)) = tensorLeftRing R S R x
    exact congrArg (tensorLeftRing R S R) (tensorUnitToBase_reads_left R S x)
  · apply RingHom.ext
    intro x
    change tensorLeftRing R S R (tensorUnitToBase R S (tensorRightRing R S R x)) = tensorRightRing R S R x
    rw [tensorUnitToBase_reads_right]
    exact DFunLike.congr_fun (tensorRing_same_scalar R S R) x

def tensorUnitTargetEquiv : S ⊗[R] R ≃+* S :=
  RingEquiv.ofRingHom (tensorUnitToBase R S) (tensorLeftRing R S R)
    (tensorUnit_base_inverse R S) (tensorUnit_tensor_inverse R S)

#print axioms tensorUnitTargetEquiv
#print axioms tensorUnitToBase_reads_left
#print axioms tensorUnitToBase_reads_right

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorUnitTarget
