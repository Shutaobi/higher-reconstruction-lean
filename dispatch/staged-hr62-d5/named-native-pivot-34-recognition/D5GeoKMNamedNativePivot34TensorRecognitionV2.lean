import D5GeoKMNamedNativePivot34Recognition
import D5GeoKMUniversalResidualNativeTensor

/-! The exact consumer of the named A3/A4 recognition. The original
uniform residual tensor over OldVChart is the literal native named
pivot, with marked images of its universal p, q, and its old VChart
coefficient inclusion. This is an affine ring statement only. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual

universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

open W4Universal W4NativeSpecialization

local instance namedTensorUniversalOldAlgebra (r : Fin 5) : Algebra (OldVChart K) (EAt K r) :=
  (oldToResidual K r).toAlgebra
local instance namedTensorChartOldAlgebra : Algebra (OldVChart K) (VChart c i) :=
  (w4OldNative c i).toAlgebra
local instance namedTensorPivotOldAlgebra (r : Fin 5) : Algebra (OldVChart K) (NativePivotAt c i r) :=
  ((nativeAtCoeff c i r).comp (w4OldNative c i)).toAlgebra

local instance namedTensorThirdSourceRing : CommRing (NativeTensorAt c i (2 : Fin 5)) :=
  Algebra.TensorProduct.instCommRing
local instance namedTensorFourthSourceRing : CommRing (NativeTensorAt c i (3 : Fin 5)) :=
  Algebra.TensorProduct.instCommRing
local instance namedTensorThirdTargetRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance namedTensorFourthTargetRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)

def nativeThirdNamedTensorEquiv : NativeTensorAt c i (2 : Fin 5) ≃+* ThirdPivot c i :=
  (nativeTensorAtEquiv c i (2 : Fin 5)).toRingEquiv.trans (nativeThirdNamedEquiv c i)

def nativeFourthNamedTensorEquiv : NativeTensorAt c i (3 : Fin 5) ≃+* FourthPivot c i :=
  (nativeTensorAtEquiv c i (3 : Fin 5)).toRingEquiv.trans (nativeFourthNamedEquiv c i)

theorem nativeThirdNamedTensorEquiv_p :
    nativeThirdNamedTensorEquiv c i (nativeTensorAtLeft c i (2 : Fin 5) (pAt K (2 : Fin 5))) =
      thirdPivotP c i :=
  (congrArg (nativeThirdNamedEquiv c i)
    ((nativeTensorAtEquiv_original_universal c i (2 : Fin 5) (pAt K 2)).trans (residualNative_P c i 2))).trans
    (nativeThirdNamedEquiv_p c i)

theorem nativeThirdNamedTensorEquiv_q :
    nativeThirdNamedTensorEquiv c i (nativeTensorAtLeft c i (2 : Fin 5) (qAt K (2 : Fin 5))) =
      thirdPivotQ c i :=
  (congrArg (nativeThirdNamedEquiv c i)
    ((nativeTensorAtEquiv_original_universal c i (2 : Fin 5) (qAt K 2)).trans (residualNative_Q c i 2))).trans
    (nativeThirdNamedEquiv_q c i)

theorem nativeFourthNamedTensorEquiv_p :
    nativeFourthNamedTensorEquiv c i (nativeTensorAtLeft c i (3 : Fin 5) (pAt K (3 : Fin 5))) =
      fourthPivotP c i :=
  (congrArg (nativeFourthNamedEquiv c i)
    ((nativeTensorAtEquiv_original_universal c i (3 : Fin 5) (pAt K 3)).trans (residualNative_P c i 3))).trans
    (nativeFourthNamedEquiv_p c i)

theorem nativeFourthNamedTensorEquiv_q :
    nativeFourthNamedTensorEquiv c i (nativeTensorAtLeft c i (3 : Fin 5) (qAt K (3 : Fin 5))) =
      fourthPivotQ c i :=
  (congrArg (nativeFourthNamedEquiv c i)
    ((nativeTensorAtEquiv_original_universal c i (3 : Fin 5) (qAt K 3)).trans (residualNative_Q c i 3))).trans
    (nativeFourthNamedEquiv_q c i)

theorem nativeThirdNamedTensorEquiv_old (a : VChart c i) :
    nativeThirdNamedTensorEquiv c i (nativeTensorAtRight c i (2 : Fin 5) a) =
      thirdPivotScalar c i a :=
  (congrArg (nativeThirdNamedEquiv c i) (nativeTensorAtEquiv_original_old c i (2 : Fin 5) a)).trans
    (nativeThirdNamedEquiv_C c i a)

theorem nativeFourthNamedTensorEquiv_old (a : VChart c i) :
    nativeFourthNamedTensorEquiv c i (nativeTensorAtRight c i (3 : Fin 5) a) =
      fourthPivotScalar c i a :=
  (congrArg (nativeFourthNamedEquiv c i) (nativeTensorAtEquiv_original_old c i (3 : Fin 5) a)).trans
    (nativeFourthNamedEquiv_C c i a)

#print axioms nativeThirdNamedTensorEquiv_p
#print axioms nativeThirdNamedTensorEquiv_q
#print axioms nativeFourthNamedTensorEquiv_p
#print axioms nativeFourthNamedTensorEquiv_q
#print axioms nativeThirdNamedTensorEquiv_old
#print axioms nativeFourthNamedTensorEquiv_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
