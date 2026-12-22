import D5GeoKMNamedNativePivot34Ideals

/-! Recognition of the two old named pivots over the same native VChart.
The first map and its inverse take the actual polynomial quotient
class to the other class of the *same* polynomial. In particular
the marked coordinates p and q are not interchanged. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual

universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance namedNativePivot34AmbientRing : CommRing (MvPolynomial Bool (VChart c i)) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Bool) (R := VChart c i)
local instance namedNativeThirdSourceRing : CommRing (NativePivotAt c i (2 : Fin 5)) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i 2)
local instance namedNativeFourthSourceRing : CommRing (NativePivotAt c i (3 : Fin 5)) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i 3)
local instance namedNativeThirdTargetRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance namedNativeFourthTargetRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)

def nativeThirdNamedEquiv : NativePivotAt c i (2 : Fin 5) ≃+* ThirdPivot c i :=
  Ideal.quotEquivOfEq (nativeThirdNamedIdeal c i)

def nativeFourthNamedEquiv : NativePivotAt c i (3 : Fin 5) ≃+* FourthPivot c i :=
  Ideal.quotEquivOfEq (nativeFourthNamedIdeal c i)

theorem nativeThirdNamedEquiv_mk (a : MvPolynomial Bool (VChart c i)) :
    nativeThirdNamedEquiv c i (nativeAtMk c i (2 : Fin 5) a) = thirdPivotMk c i a :=
  Ideal.quotEquivOfEq_mk _ _

theorem nativeFourthNamedEquiv_mk (a : MvPolynomial Bool (VChart c i)) :
    nativeFourthNamedEquiv c i (nativeAtMk c i (3 : Fin 5) a) = fourthPivotMk c i a :=
  Ideal.quotEquivOfEq_mk _ _

theorem nativeThirdNamedEquiv_symm_mk (a : MvPolynomial Bool (VChart c i)) :
    (nativeThirdNamedEquiv c i).symm (thirdPivotMk c i a) = nativeAtMk c i (2 : Fin 5) a :=
  (RingEquiv.symm_apply_eq _).2 (nativeThirdNamedEquiv_mk c i a).symm

theorem nativeFourthNamedEquiv_symm_mk (a : MvPolynomial Bool (VChart c i)) :
    (nativeFourthNamedEquiv c i).symm (fourthPivotMk c i a) = nativeAtMk c i (3 : Fin 5) a :=
  (RingEquiv.symm_apply_eq _).2 (nativeFourthNamedEquiv_mk c i a).symm

theorem nativeThirdNamedEquiv_p :
    nativeThirdNamedEquiv c i (nativeAtP c i (2 : Fin 5)) = thirdPivotP c i :=
  nativeThirdNamedEquiv_mk c i (MvPolynomial.X false)

theorem nativeThirdNamedEquiv_q :
    nativeThirdNamedEquiv c i (nativeAtQ c i (2 : Fin 5)) = thirdPivotQ c i :=
  nativeThirdNamedEquiv_mk c i (MvPolynomial.X true)

theorem nativeFourthNamedEquiv_p :
    nativeFourthNamedEquiv c i (nativeAtP c i (3 : Fin 5)) = fourthPivotP c i :=
  nativeFourthNamedEquiv_mk c i (MvPolynomial.X false)

theorem nativeFourthNamedEquiv_q :
    nativeFourthNamedEquiv c i (nativeAtQ c i (3 : Fin 5)) = fourthPivotQ c i :=
  nativeFourthNamedEquiv_mk c i (MvPolynomial.X true)

theorem nativeThirdNamedEquiv_C (a : VChart c i) :
    nativeThirdNamedEquiv c i (nativeAtCoeff c i (2 : Fin 5) a) = thirdPivotScalar c i a :=
  nativeThirdNamedEquiv_mk c i (MvPolynomial.C a)

theorem nativeFourthNamedEquiv_C (a : VChart c i) :
    nativeFourthNamedEquiv c i (nativeAtCoeff c i (3 : Fin 5) a) = fourthPivotScalar c i a :=
  nativeFourthNamedEquiv_mk c i (MvPolynomial.C a)

#print axioms nativeThirdNamedEquiv_mk
#print axioms nativeFourthNamedEquiv_mk
#print axioms nativeThirdNamedEquiv_symm_mk
#print axioms nativeFourthNamedEquiv_symm_mk
#print axioms nativeThirdNamedEquiv_p
#print axioms nativeThirdNamedEquiv_q
#print axioms nativeFourthNamedEquiv_p
#print axioms nativeFourthNamedEquiv_q
#print axioms nativeThirdNamedEquiv_C
#print axioms nativeFourthNamedEquiv_C

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
