import D5ActualModulePresheafCokernelSheafifySectionV2

/-! The two actual quotient factorizations identify the
sheafified presheaf cokernel with the literal sheaf cokernel. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {X : Scheme.{u}} {E I : X.Modules}

def nativeActualModulePresheafCokernelSheafifyIso (j : E ⟶ I) :
    nativeActualModulePresheafCokernelSheafified j ≅ cokernel j where
  hom := nativeActualModulePresheafCokernelSheafifyToLiteral j
  inv := nativeActualModulePresheafCokernelLiteralToSheafify j
  hom_inv_id := by
    let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.val)
    let η := nativeActualModulePresheafCokernelSheafifyUnit j
    let e := nativeActualModulePresheafCokernelSheafifyToLiteral j
    let w := nativeActualModulePresheafCokernelLiteralToSheafify j
    apply (adj.homEquiv (cokernel j.val) (nativeActualModulePresheafCokernelSheafified j)).injective
    change η ≫ e.val ≫ w.val = η ≫ 𝟙 (nativeActualModulePresheafCokernelSheafified j).val
    calc
      _ = nativeActualModulePresheafCokernelToLiteral j ≫ w.val :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun k => k ≫ w.val)
            (nativeActualModulePresheafCokernelSheafifyToLiteral_unitFac j))
      _ = η := by
        apply (cancel_epi (cokernel.π j.val)).1
        rw [← Category.assoc, nativeActualModulePresheafCokernelToLiteral_fac,
          nativeActualModulePresheafCokernelLiteralToSheafify_fac]
      _ = _ := (Category.comp_id _).symm
  inv_hom_id := nativeActualModulePresheafCokernelLiteralToSheafify_comp j

theorem nativeActualModulePresheafCokernelSheafifyIso_hom (j : E ⟶ I) :
    (nativeActualModulePresheafCokernelSheafifyIso j).hom =
      nativeActualModulePresheafCokernelSheafifyToLiteral j := rfl

#print axioms nativeActualModulePresheafCokernelSheafifyIso
#print axioms nativeActualModulePresheafCokernelSheafifyIso_hom
end HigherReconstruction.D5ActualAffine
end
