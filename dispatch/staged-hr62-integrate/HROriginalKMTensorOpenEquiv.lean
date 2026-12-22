import HROriginalKMTensorOpenMaps

/-! Tensoring a fixed true principal open agrees with taking the same
principal open in the tensor, preserving both original inclusions.
All inverses are checked by exact universal properties. -/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorOpenEquiv

open HROriginalKMTensorUniversalTools HROriginalKMTensorOpenMaps
universe u
variable (R S E : Type u) [CommRing R] [CommRing S] [CommRing E] [Algebra R S] [Algebra R E]
variable (d : E)

local instance : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d

theorem openTensorToTensorOpen_on_whole :
    (openTensorToTensorOpen R S E d).comp (tensor_to_openTensor R S E d) =
      algebraMap (S ⊗[R] E) (TensorThenOpen R S E d) := by
  apply tensorRingHom_ext R S E
  · apply RingHom.ext
    intro x
    change openTensorToTensorOpen R S E d
      (tensor_to_openTensor R S E d (tensorLeftRing R S E x)) = _
    rw [tensor_to_openTensor_left, openTensorToTensorOpen_left]
    rfl
  · apply RingHom.ext
    intro a
    change openTensorToTensorOpen R S E d
      (tensor_to_openTensor R S E d (tensorRightRing R S E a)) = _
    rw [tensor_to_openTensor_right, openTensorToTensorOpen_right, openChartToTensorOpen_original]
    rfl

private theorem tensorThenOpen_inverse :
    (openTensorToTensorOpen R S E d).comp (tensorOpenToOpenTensor R S E d) =
      RingHom.id (TensorThenOpen R S E d) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (tensorRightRing R S E d))
  apply RingHom.ext
  intro z
  change openTensorToTensorOpen R S E d
    (tensorOpenToOpenTensor R S E d (algebraMap (S ⊗[R] E) (TensorThenOpen R S E d) z)) = _
  rw [tensorOpenToOpenTensor_original]
  exact DFunLike.congr_fun (openTensorToTensorOpen_on_whole R S E d) z

private theorem openThenTensor_inverse :
    (tensorOpenToOpenTensor R S E d).comp (openTensorToTensorOpen R S E d) =
      RingHom.id (OpenThenTensor R S E d) := by
  apply tensorRingHom_ext R S (Localization.Away d)
  · apply RingHom.ext
    intro x
    change tensorOpenToOpenTensor R S E d
      (openTensorToTensorOpen R S E d (tensorLeftRing R S (Localization.Away d) x)) =
        tensorLeftRing R S (Localization.Away d) x
    rw [openTensorToTensorOpen_left, tensorOpenToOpenTensor_original, tensor_to_openTensor_left]
  · apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro a
    change tensorOpenToOpenTensor R S E d
      (openTensorToTensorOpen R S E d (tensorRightRing R S (Localization.Away d)
        (algebraMap E (Localization.Away d) a))) = tensorRightRing R S (Localization.Away d)
          (algebraMap E (Localization.Away d) a)
    rw [openTensorToTensorOpen_right, openChartToTensorOpen_original, tensorOpenToOpenTensor_original,
      tensor_to_openTensor_right]

def actualTensorOpenEquiv : OpenThenTensor R S E d ≃+* TensorThenOpen R S E d :=
  RingEquiv.ofRingHom (openTensorToTensorOpen R S E d) (tensorOpenToOpenTensor R S E d)
    (tensorThenOpen_inverse R S E d) (openThenTensor_inverse R S E d)

theorem actualTensorOpenEquiv_reads_whole (z : S ⊗[R] E) :
    actualTensorOpenEquiv R S E d (tensor_to_openTensor R S E d z) =
      algebraMap (S ⊗[R] E) (TensorThenOpen R S E d) z :=
  DFunLike.congr_fun (openTensorToTensorOpen_on_whole R S E d) z

#print axioms openTensorToTensorOpen_on_whole
#print axioms actualTensorOpenEquiv
#print axioms actualTensorOpenEquiv_reads_whole

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorOpenEquiv
