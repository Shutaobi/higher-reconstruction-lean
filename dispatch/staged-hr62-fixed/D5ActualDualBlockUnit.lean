import D5ActualDualBlockUnitAmbientMap
import D5ActualDualViaFunctionalBlockSections

/-! The original projection p gives the actual dual unit arrow into
the fixed-block dual sheaf. Its section at 1 is p itself on the
actual meet coefficient, with no supplied dual unit. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem nativeActualDualUnitAmbientMap_annihilated (p : T ⟶ nativeStructureModule X) :
    nativeActualDualUnitAmbientMap p ≫ nativeActualFunctionalBlockKernelMap T = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro r
  let W := V.unop
  let B := nativeActualFunctionalBlockAmbient T
  let E := nativeActualMeetEndModuleSheaf B
  let ψ := nativeActualDualUnitAmbientMap p
  let κ := nativeActualFunctionalBlockKernelMap T
  let l : chartRing W →ₗ[chartRing W] chartSections W E := ((ψ ≫ κ).val.app V).hom
  let z : End (nativeActualMeetCoefficientSheaf W B) := ψ.val.app V (1 : chartRing W)
  have hz : nativeActualMeetFunctionalBlockProject T W z = z := by
    change nativeActualMeetFunctionalBlockProject T W
        (ψ.val.app (op W) (1 : chartRing W)) = ψ.val.app (op W) (1 : chartRing W)
    rw [nativeActualDualUnitAmbientMap_one]
    exact congrArg (nativeActualMeetFunctionalIntoBlock T W)
      (nativeActualMeetFunctionalOutOfBlock_into T W (nativeActualMeetCoefficientModuleMap W p))
  have h1 : l (1 : chartRing W) = 0 :=
    (nativeActualFunctionalBlockKernelMap_sections T W z).trans (sub_eq_zero.mpr hz.symm)
  change l r = 0
  calc
    _ = l (r • (1 : chartRing W)) := congrArg (fun a : chartRing W => l a) (mul_one r).symm
    _ = r • l (1 : chartRing W) := l.map_smul r 1
    _ = _ := by rw [h1, smul_zero]

def nativeActualDualBlockUnit (p : T ⟶ nativeStructureModule X) :
    nativeStructureModule X ⟶ nativeActualDualViaFunctionalBlock T :=
  kernel.lift (nativeActualFunctionalBlockKernelMap T) (nativeActualDualUnitAmbientMap p)
    (nativeActualDualUnitAmbientMap_annihilated p)

theorem nativeActualDualBlockUnit_one (W : X.Opens) (p : T ⟶ nativeStructureModule X) :
    nativeActualDualSectionMeetHom T W
      ((nativeActualDualBlockUnit p).val.app (op W) (1 : chartRing W)) =
      nativeActualMeetCoefficientModuleMap W p := by
  change nativeActualMeetFunctionalOutOfBlock T W
    (nativeActualDualSectionFixedBlock T W
      ((nativeActualDualBlockUnit p).val.app (op W) (1 : chartRing W))).val = _
  rw [nativeActualDualSectionFixedBlock_reads]
  have h : nativeActualDualBlockUnit p ≫ kernel.ι (nativeActualFunctionalBlockKernelMap T) =
      nativeActualDualUnitAmbientMap p := kernel.lift_ι _ _ _
  have hW := congrArg (fun f : nativeStructureModule X ⟶
    nativeActualMeetEndModuleSheaf (nativeActualFunctionalBlockAmbient T) =>
      f.val.app (op W) (1 : chartRing W)) h
  change (kernel.ι (nativeActualFunctionalBlockKernelMap T)).val.app (op W)
    ((nativeActualDualBlockUnit p).val.app (op W) (1 : chartRing W)) =
      (nativeActualDualUnitAmbientMap p).val.app (op W) (1 : chartRing W) at hW
  rw [hW, nativeActualDualUnitAmbientMap_one]
  exact nativeActualMeetFunctionalOutOfBlock_into T W (nativeActualMeetCoefficientModuleMap W p)

#print axioms nativeActualDualBlockUnit
#print axioms nativeActualDualBlockUnit_one
end HigherReconstruction.D5ActualAffine
end
