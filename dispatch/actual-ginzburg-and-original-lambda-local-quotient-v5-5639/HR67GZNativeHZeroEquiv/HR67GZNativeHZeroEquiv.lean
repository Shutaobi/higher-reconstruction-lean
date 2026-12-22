import HigherReconstruction.HR67GZNativeHZeroCycleCoordinates
import HigherReconstruction.HR67HZeroQuotientCoordinates

/-! The original E source and its original degree-zero boundary quotient. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}
variable (E : CoefficientDifferential (k:=k) q)
def nativeGZHZeroEquiv :
    (whole (nativeGZSourcePC E)).H 0 ≃ₗ[k] (hZeroAlgebra E).T := by
  let Z : Type u := ↥((whole (nativeGZSourcePC E)).Z 0)
  letI : AddCommGroup Z := inferInstanceAs (AddCommGroup ↥((whole (nativeGZSourcePC E)).Z 0))
  letI : Module k Z := inferInstanceAs (Module k ↥((whole (nativeGZSourcePC E)).Z 0))
  let P : Submodule k Z := (whole (nativeGZSourcePC E)).Bd 0
  let W : Type u := ZeroArray k q
  letI : AddCommGroup W := inferInstanceAs (AddCommGroup (ZeroArray k q))
  letI : Module k W := inferInstanceAs (Module k (ZeroArray k q))
  let Q : Submodule k W := boundariesZero E
  let a : Z ≃ₗ[k] W := nativeGZZeroCycleEquiv E
  have ha : P.map a.toLinearMap = Q := nativeGZZeroBoundary_image E
  let f :=
    @slotBoundaryQuotientEquiv k Z W
      (inferInstance : Ring k) (inferInstance : AddCommGroup Z) (inferInstance : Module k Z)
      (inferInstance : AddCommGroup W) (inferInstance : Module k W) P Q a ha
  exact f

theorem nativeGZHZeroEquiv_class (z : (whole (nativeGZSourcePC E)).Z 0) :
    nativeGZHZeroEquiv E (Submodule.Quotient.mk z) =
      (boundariesZero E).mkQ (degreeProjection 0 (chart.values z.val)) := by
  let Z : Type u := ↥((whole (nativeGZSourcePC E)).Z 0)
  letI : AddCommGroup Z := inferInstanceAs (AddCommGroup ↥((whole (nativeGZSourcePC E)).Z 0))
  letI : Module k Z := inferInstanceAs (Module k ↥((whole (nativeGZSourcePC E)).Z 0))
  let P : Submodule k Z := (whole (nativeGZSourcePC E)).Bd 0
  let W : Type u := ZeroArray k q
  letI : AddCommGroup W := inferInstanceAs (AddCommGroup (ZeroArray k q))
  letI : Module k W := inferInstanceAs (Module k (ZeroArray k q))
  let Q : Submodule k W := boundariesZero E
  let a : Z ≃ₗ[k] W := nativeGZZeroCycleEquiv E
  have ha : P.map a.toLinearMap = Q := nativeGZZeroBoundary_image E
  exact @slotBoundaryQuotientEquiv_mk k Z W
    (inferInstance : Ring k) (inferInstance : AddCommGroup Z) (inferInstance : Module k Z)
    (inferInstance : AddCommGroup W) (inferInstance : Module k W) P Q a ha z

#print axioms nativeGZHZeroEquiv
#print axioms nativeGZHZeroEquiv_class
end HigherReconstruction.PCDual.GZ.Literal
end
