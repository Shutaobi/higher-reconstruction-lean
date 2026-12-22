import HROriginalKMTensorUniversalTools
import Mathlib.RingTheory.Localization.BaseChange

/-! Two comparison arrows for a fixed principal open and the same
principal open after tensoring. All localization-algebra dictionaries
are explicit: the base action on the open is not the chart action. -/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorOpenMaps

open HROriginalKMTensorUniversalTools
universe u
variable (R S E : Type u) [CommRing R] [CommRing S] [CommRing E] [Algebra R S] [Algebra R E]
variable (d : E)

def oldOpenRead : E →+* Localization.Away d := algebraMap E (Localization.Away d)

def oldOpenScalar : R →+* Localization.Away d :=
  (oldOpenRead E d).comp (algebraMap R E)

def localChartBaseAlgebra : Algebra R (Localization.Away d) := (oldOpenScalar R E d).toAlgebra

abbrev TensorThenOpen : Type u := Localization.Away (tensorRightRing R S E d)

abbrev OpenThenTensor : Type u :=
  letI : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d
  S ⊗[R] Localization.Away d

instance openThenTensorCommRing : CommRing (OpenThenTensor R S E d) := by
  letI : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d
  exact inferInstanceAs (CommRing (S ⊗[R] Localization.Away d))

def openTensorLeft : S →+* OpenThenTensor R S E d := by
  letI : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d
  exact tensorLeftRing R S (Localization.Away d)

def openTensorRight : Localization.Away d →+* OpenThenTensor R S E d := by
  letI : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d
  exact tensorRightRing R S (Localization.Away d)

private theorem openTensor_sameScalar :
    (openTensorLeft R S E d).comp (algebraMap R S) =
      ((openTensorRight R S E d).comp (oldOpenRead E d)).comp (algebraMap R E) := by
  letI : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d
  apply RingHom.ext
  intro x
  exact DFunLike.congr_fun (tensorRing_same_scalar R S (Localization.Away d)) x

def tensor_to_openTensor : S ⊗[R] E →+* OpenThenTensor R S E d :=
  tensorRingLift R S E (openTensorLeft R S E d)
    ((openTensorRight R S E d).comp (oldOpenRead E d)) (openTensor_sameScalar R S E d)

theorem tensor_to_openTensor_left (x : S) :
    tensor_to_openTensor R S E d (tensorLeftRing R S E x) = openTensorLeft R S E d x :=
  DFunLike.congr_fun (tensorRingLift_left R S E _ _ _) x

theorem tensor_to_openTensor_right (a : E) :
    tensor_to_openTensor R S E d (tensorRightRing R S E a) =
      openTensorRight R S E d (oldOpenRead E d a) :=
  DFunLike.congr_fun (tensorRingLift_right R S E _ _ _) a

private theorem tensor_to_openTensor_d_isUnit :
    IsUnit (tensor_to_openTensor R S E d (tensorRightRing R S E d)) := by
  rw [tensor_to_openTensor_right]
  exact IsUnit.map (openTensorRight R S E d)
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
    openChartToTensorOpen R S E d (oldOpenRead E d a) =
      algebraMap (S ⊗[R] E) (TensorThenOpen R S E d) (tensorRightRing R S E a) :=
  IsLocalization.Away.lift_eq (S := Localization.Away d)
    (g := (algebraMap (S ⊗[R] E) (TensorThenOpen R S E d)).comp (tensorRightRing R S E))
    d (openChartRead_d_unit R S E d) a

private theorem openTensorToTensorOpen_sameBase :
    ((algebraMap (S ⊗[R] E) (TensorThenOpen R S E d)).comp (tensorLeftRing R S E)).comp (algebraMap R S) =
      (openChartToTensorOpen R S E d).comp (oldOpenScalar R E d) := by
  apply RingHom.ext
  intro b
  change algebraMap _ (TensorThenOpen R S E d) (tensorLeftRing R S E (algebraMap R S b)) =
    openChartToTensorOpen R S E d (oldOpenRead E d (algebraMap R E b))
  rw [openChartToTensorOpen_original]
  exact congrArg (algebraMap _ (TensorThenOpen R S E d)) (DFunLike.congr_fun (tensorRing_same_scalar R S E) b)

def openTensorToTensorOpen : OpenThenTensor R S E d →+* TensorThenOpen R S E d := by
  letI : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d
  exact tensorRingLift R S (Localization.Away d)
    ((algebraMap (S ⊗[R] E) (TensorThenOpen R S E d)).comp (tensorLeftRing R S E))
    (openChartToTensorOpen R S E d) (openTensorToTensorOpen_sameBase R S E d)

theorem openTensorToTensorOpen_left (x : S) :
    openTensorToTensorOpen R S E d (openTensorLeft R S E d x) =
      algebraMap (S ⊗[R] E) (TensorThenOpen R S E d) (tensorLeftRing R S E x) := by
  letI : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d
  exact DFunLike.congr_fun (tensorRingLift_left R S (Localization.Away d) _ _ _) x

theorem openTensorToTensorOpen_right (a : Localization.Away d) :
    openTensorToTensorOpen R S E d (openTensorRight R S E d a) =
      openChartToTensorOpen R S E d a := by
  letI : Algebra R (Localization.Away d) := localChartBaseAlgebra R E d
  exact DFunLike.congr_fun (tensorRingLift_right R S (Localization.Away d) _ _ _) a

#print axioms tensor_to_openTensor_left
#print axioms tensor_to_openTensor_right
#print axioms tensorOpenToOpenTensor_original
#print axioms openChartToTensorOpen_original
#print axioms openTensorToTensorOpen_left
#print axioms openTensorToTensorOpen_right

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorOpenMaps
