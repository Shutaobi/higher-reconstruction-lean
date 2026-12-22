import D5GeoKMOriginalResidualCanonicalCommonPivotTriple
import D5GeoKMOriginalResidualNativeOverlapTensorEquiv

/-! The native common-overlap transition is the original graph
transition after change of base along the actual old v-chart. Its
three-chart cocycle follows by conjugating the genuine universal
graph cocycle by the switched native tensor identifications. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal W4NativeSpecialization UniversalResidual
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance commonUniversalAlg (r : Fin 5) (J : Finset (Fin 4)) :
    Algebra (OldVChart K) (SwitchedPivot K r J) := (universalSwitchedOldBase K r J).toAlgebra
local instance commonNativeOldAlg : Algebra (OldVChart K) (VChart c i) :=
  (w4OldNative c i).toAlgebra
local instance commonNativeAlg (r : Fin 5) (J : Finset (Fin 4)) :
    Algebra (OldVChart K) (NativeSwitchedPivot c i r J) :=
  (((openNativeSwitchedPivot c i r J).comp (nativeAtCoeff c i r)).comp (w4OldNative c i)).toAlgebra

def actualNativeCommonTransition (r s : Fin 5) (hrs : r ≤ s) (J : Finset (Fin 4))
    (hJ : changingSlots r s ⊆ J) :
    NativeSwitchedPivot c i r J →ₐ[OldVChart K] NativeSwitchedPivot c i s J :=
  (actualNativeSwitchedTensorEquiv c i s J).toAlgHom.comp
    ((Algebra.TensorProduct.map (commonPivotTransitionAlg K r s hrs J hJ)
      (AlgHom.id (OldVChart K) (VChart c i))).comp
       (actualNativeSwitchedTensorEquiv c i r J).symm.toAlgHom)

theorem actualNativeCommonTransition_cocycle (r s t : Fin 5) (hrs : r ≤ s) (hst : s ≤ t) :
    (actualNativeCommonTransition c i s t hst (changingSlots r t) (lastTwoCommonSlots r s t hrs hst)).comp
      (actualNativeCommonTransition c i r s hrs (changingSlots r t) (firstTwoCommonSlots r s t hrs hst)) =
        actualNativeCommonTransition c i r t (hrs.trans hst) (changingSlots r t) (fun _ h => h) := by
  let J := changingSlots r t
  let h₁ := firstTwoCommonSlots r s t hrs hst
  let h₂ := lastTwoCommonSlots r s t hrs hst
  let f₁ := commonPivotTransitionAlg K r s hrs J h₁
  let f₂ := commonPivotTransitionAlg K s t hst J h₂
  let f := commonPivotTransitionAlg K r t (hrs.trans hst) J (fun _ h => h)
  let idV := AlgHom.id (OldVChart K) (VChart c i)
  apply AlgHom.ext
  intro a
  let x := (actualNativeSwitchedTensorEquiv c i r J).symm a
  let e := actualNativeSwitchedTensorEquiv c i s J
  let tE := actualNativeSwitchedTensorEquiv c i t J
  change tE (Algebra.TensorProduct.map f₂ idV (e.symm (e (Algebra.TensorProduct.map f₁ idV x)))) =
    tE (Algebra.TensorProduct.map f idV x)
  rw [AlgEquiv.symm_apply_apply]
  apply congrArg tE
  have h := Algebra.TensorProduct.map_comp f₂ f₁ idV idV
  have hbase : f₂.comp f₁ = f := commonPivotTransition_cocycle K r s t hrs hst
  have hV : idV.comp idV = idV := rfl
  rw [hbase, hV] at h
  exact (DFunLike.congr_fun h x).symm

#print axioms actualNativeCommonTransition
#print axioms actualNativeCommonTransition_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
