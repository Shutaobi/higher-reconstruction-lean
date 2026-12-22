import D5ActualModulePresheafCokernelSheafifyRead

/-! Read the actual comparison to the sheaf cokernel on the unit
of module sheafification. All arrows keep the literal cokernel
and its own quotient map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

attribute [local instance] Types.instFunLike Types.instConcreteCategory

universe u
variable {X : Scheme.{u}} {E I : X.Modules}

abbrev nativeActualModulePresheafCokernelSheafified (j : E ⟶ I) : X.Modules :=
  (PresheafOfModules.sheafification.{u} (𝟙 X.ringCatSheaf.val)).obj (cokernel j.val)

def nativeActualModulePresheafCokernelSheafifyUnit (j : E ⟶ I) :
    cokernel j.val ⟶ (nativeActualModulePresheafCokernelSheafified j).val :=
  (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.val)).unit.app
    (cokernel j.val)

theorem nativeActualModulePresheafCokernelSheafifyToLiteral_unitFac (j : E ⟶ I) :
    nativeActualModulePresheafCokernelSheafifyUnit j ≫
      (nativeActualModulePresheafCokernelSheafifyToLiteral j).val =
      nativeActualModulePresheafCokernelToLiteral j := by
  let e := nativeActualModulePresheafCokernelSheafifyToLiteral j
  let p := nativeActualModulePresheafCokernelToLiteral j
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.val)
  let H := PresheafOfModules.sheafificationHomEquiv.{u}
    (𝟙 X.ringCatSheaf.val) (P := cokernel j.val) (F := cokernel j)
  calc
    _ = adj.homEquiv (cokernel j.val) (cokernel j) e := rfl
    _ = H e := PresheafOfModules.sheafificationAdjunction_homEquiv_apply
      (𝟙 X.ringCatSheaf.val) e
    _ = p := H.apply_symm_apply p

theorem nativeActualModulePresheafCokernelSheafifyToLiteral_quotientFac (j : E ⟶ I) :
    cokernel.π j.val ≫ nativeActualModulePresheafCokernelSheafifyUnit j ≫
      (nativeActualModulePresheafCokernelSheafifyToLiteral j).val = (cokernel.π j).val := by
  rw [nativeActualModulePresheafCokernelSheafifyToLiteral_unitFac]
  exact nativeActualModulePresheafCokernelToLiteral_fac j

#print axioms nativeActualModulePresheafCokernelSheafifyUnit
#print axioms nativeActualModulePresheafCokernelSheafifyToLiteral_unitFac
#print axioms nativeActualModulePresheafCokernelSheafifyToLiteral_quotientFac
end HigherReconstruction.D5ActualAffine
end
