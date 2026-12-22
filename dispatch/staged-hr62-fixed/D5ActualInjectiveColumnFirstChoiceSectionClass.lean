import D5ActualModuleInjectiveFirstChoiceDifference
import D5ActualInjectiveColumnFirstCokernelBoundary

/-! Degree-one class read for the literal first cokernels of two
injective columns of the same sheaf. The negative-class convention is
exactly the original one. No derived comparison or vanishing is presumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveFirstChoiceMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
variable {X : Scheme.{u}} {E : X.Modules}
variable {P Q : NativeActualModuleInjectiveCokernelColumn E}

theorem quotientMap_sectionClass_respects
    (L : NativeActualModuleInjectiveFirstChoiceMap P Q) (V : X.Opensᵒᵖ)
    (z z' : (cokernel P.1.f).val.obj V)
    (h : P.firstCokernelVerticalNegativeClass V z = P.firstCokernelVerticalNegativeClass V z') :
    Q.firstCokernelVerticalNegativeClass V (L.quotientMap.val.app V z) =
      Q.firstCokernelVerticalNegativeClass V (L.quotientMap.val.app V z') := by
  obtain ⟨x, hx⟩ := (P.firstCokernelVerticalNegativeClass_eq_iff V z z').1 h
  apply (Q.firstCokernelVerticalNegativeClass_eq_iff V _ _).2
  refine ⟨L.hom.val.app V x, ?_⟩
  have hf : L.quotientMap.val.app V ((cokernel.π P.1.f).val.app V x) =
      (cokernel.π Q.1.f).val.app V (L.hom.val.app V x) :=
    congrArg (fun g : P.1.J ⟶ cokernel Q.1.f => g.val.app V x) L.quotientMap_fac
  calc
    _ = L.quotientMap.val.app V ((cokernel.π P.1.f).val.app V x) := hf.symm
    _ = L.quotientMap.val.app V (z' - z) :=
      congrArg (fun y : (cokernel P.1.f).val.obj V => L.quotientMap.val.app V y) hx
    _ = _ := map_sub (L.quotientMap.val.app V).hom z' z

theorem quotientMap_sectionClass_independent
    (L M : NativeActualModuleInjectiveFirstChoiceMap P Q) (V : X.Opensᵒᵖ)
    (z : (cokernel P.1.f).val.obj V) :
    Q.firstCokernelVerticalNegativeClass V (L.quotientMap.val.app V z) =
      Q.firstCokernelVerticalNegativeClass V (M.quotientMap.val.app V z) := by
  apply (Q.firstCokernelVerticalNegativeClass_eq_iff V _ _).2
  refine ⟨(M.differenceFactor L).val.app V z, ?_⟩
  let F : X.Modules ⥤ ModuleCat.{u} (X.ringCatSheaf.val.obj V) :=
    SheafOfModules.evaluation X.ringCatSheaf V
  have h := F.congr_map (M.quotientMap_sub L)
  rw [F.map_sub, F.map_comp] at h
  exact (congrArg
    (fun g : F.obj (cokernel P.1.f) ⟶ F.obj (cokernel Q.1.f) => g z) h).symm

#print axioms NativeActualModuleInjectiveFirstChoiceMap.quotientMap_sectionClass_respects
#print axioms NativeActualModuleInjectiveFirstChoiceMap.quotientMap_sectionClass_independent
end HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveFirstChoiceMap
end
