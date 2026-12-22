import HROriginalKMTensorUniversalTools
import Mathlib.RingTheory.Localization.BaseChange

/-!
Both natural comparison arrows between a tensor of a principal open
and the unchanged principal open in the tensor, with typed original
generator readbacks.  No flatness hypothesis and no Γ–Spec import.
-/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorOpenMaps

open HROriginalKMTensorUniversalTools
universe u
variable (R S E : Type u) [CommRing R] [CommRing S] [CommRing E] [Algebra R S] [Algebra R E]
variable (d : E)

def localChartBaseAlgebra : Algebra R (Localization.Away d) :=
  ((algebraMap E (Localization.Away d)).comp (algebraMap R E)).toAlgebra

local instance : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d

abbrev TensorThenOpen := Localization.Away (tensorRightRing R S E d)
abbrev OpenThenTensor := S ⊗[R] Localization.Away d

def tensor_to_openTensor : S ⊗[R] E →+* OpenThenTensor R S E d :=
  tensorRingLift R S E (tensorLeftRing R S (Localization.Away d))
    ((tensorRightRing R S (Localization.Away d)).comp (algebraMap E (Localization.Away d)))
    (tensorRing_same_scalar R S (Localization.Away d))

theorem tensor_to_openTensor_left (x : S) :
    tensor_to_openTensor R S E d (tensorLeftRing R S E x) = tensorLeftRing R S (Localization.Away d) x :=
  DFunLike.congr_fun (tensorRingLift_left R S E _ _ _) x

theorem tensor_to_openTensor_right (a : E) :
    tensor_to_openTensor R S E d (tensorRightRing R S E a) =
      tensorRightRing R S (Localization.Away d) (algebraMap E (Localization.Away d) a) :=
  DFunLike.congr_fun (tensorRingLift_right R S E _ _ _) a

private theorem tensor_to_openTensor_d_isUnit :
    IsUnit (tensor_to_openTensor R S E d (tensorRightRing R S E d)) := by
  rw [tensor_to_openTensor_right]
  exact IsUnit.map (tensorRightRing R S (Localization.Away d))
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d)

def tensorOpenToOpenTensor : TensorThenOpen R S E d →+* OpenThenTensor R S E d :=
  IsLocalization.Away.lift (S := TensorThenOpen R S E d) (g := tensor_to_openTensor R S E d)
    (tensorRightRing R S E d) (tensor_to_openTensor_d_isUnit R S E d)

theorem tensorOpenToOpenTensor_original (z : S ⊗[R] E) :
    tensorOpenToOpenTensor R S E d (algebraMap (S ⊗[R] E) (TensorThenOpen R S E d) z) =
      tensor_to_openTensor R S E d z :=
  IsLocalization.Away.lift_eq (S := TensorThenOpen R S E d) (g := tensor_to_openTensor R S E d)
    (tensorRightRing R S E d) (tensor_to_openTensor_d_isUnit R S E d) z

private theorem openChartRead_d_unit :
    IsUnit (algebraMap (S ⊗[R] E) (TensorThenOpen R S E d) (tensorRightRing R S E d)) :=
  IsLocalization.Away.algebraMap_isUnit (S := TensorThenOpen R S E d) (tensorRightRing R S E d)

def openChartToTensorOpen : Localization.Away d →+* TensorThenOpen R S E d :=
  IsLocalization.Away.lift (S := Localization.Away d)
    (g := (algebraMap (S ⊗[R] E) (TensorThenOpen R S E d)).comp (tensorRightRing R S E))
    d (openChartRead_d_unit R S E d)

theorem openChartToTensorOpen_original (a : E) :
    openChartToTensorOpen R S E d (algebraMap E (Localization.Away d) a) =
      algebraMap (S ⊗[R] E) (TensorThenOpen R S E d) (tensorRightRing R S E a) :=
  IsLocalization.Away.lift_eq d (openChartRead_d_unit R S E d) a

private theorem openTensorToTensorOpen_sameBase :
    ((algebraMap (S ⊗[R] E) (TensorThenOpen R S E d)).comp (tensorLeftRing R S E)).comp (algebraMap R S) =
      (openChartToTensorOpen R S E d).comp (algebraMap R (Localization.Away d)) := by
  apply RingHom.ext
  intro b
  change algebraMap _ (TensorThenOpen R S E d) (tensorLeftRing R S E (algebraMap R S b)) =
    openChartToTensorOpen R S E d (algebraMap E (Localization.Away d) (algebraMap R E b))
  rw [openChartToTensorOpen_original]
  exact congrArg (algebraMap _ (TensorThenOpen R S E d)) (DFunLike.congr_fun (tensorRing_same_scalar R S E) b)

def openTensorToTensorOpen : OpenThenTensor R S E d →+* TensorThenOpen R S E d :=
  tensorRingLift R S (Localization.Away d)
    ((algebraMap (S ⊗[R] E) (TensorThenOpen R S E d)).comp (tensorLeftRing R S E))
    (openChartToTensorOpen R S E d) (openTensorToTensorOpen_sameBase R S E d)

theorem openTensorToTensorOpen_left (x : S) :
    openTensorToTensorOpen R S E d (tensorLeftRing R S (Localization.Away d) x) =
      algebraMap (S ⊗[R] E) (TensorThenOpen R S E d) (tensorLeftRing R S E x) :=
  DFunLike.congr_fun (tensorRingLift_left R S (Localization.Away d) _ _ _) x

theorem openTensorToTensorOpen_right (a : Localization.Away d) :
    openTensorToTensorOpen R S E d (tensorRightRing R S (Localization.Away d) a) =
      openChartToTensorOpen R S E d a :=
  DFunLike.congr_fun (tensorRingLift_right R S (Localization.Away d) _ _ _) a

#print axioms tensor_to_openTensor_left
#print axioms tensor_to_openTensor_right
#print axioms tensorOpenToOpenTensor_original
#print axioms openChartToTensorOpen_original
#print axioms openTensorToTensorOpen_left
#print axioms openTensorToTensorOpen_right

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorOpenMaps
