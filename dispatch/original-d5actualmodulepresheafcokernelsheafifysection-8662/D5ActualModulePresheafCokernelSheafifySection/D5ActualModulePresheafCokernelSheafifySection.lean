import D5ActualModulePresheafCokernelSheafifyFactor

/-! Lift the literal presheaf quotient followed by the sheafification
unit through the original sheaf quotient. Only the literal cokernel
universal property is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {X : Scheme.{u}} {E I : X.Modules}

private def nativeActualModulePresheafSheafifiedQuotient (j : E ⟶ I) :
    I ⟶ nativeActualModulePresheafCokernelSheafified j :=
  ⟨cokernel.π j.val ≫ nativeActualModulePresheafCokernelSheafifyUnit j⟩

private theorem nativeActualModulePresheafSheafifiedQuotient_condition (j : E ⟶ I) :
    j ≫ nativeActualModulePresheafSheafifiedQuotient j = 0 := by
  let F := SheafOfModules.forget.{u} X.ringCatSheaf
  apply F.map_injective
  rw [Functor.map_comp, Functor.map_zero]
  change j.val ≫ cokernel.π j.val ≫ nativeActualModulePresheafCokernelSheafifyUnit j = 0
  rw [← Category.assoc, cokernel.condition, zero_comp]

def nativeActualModulePresheafCokernelLiteralToSheafify (j : E ⟶ I) :
    cokernel j ⟶ nativeActualModulePresheafCokernelSheafified j :=
  cokernel.desc j (nativeActualModulePresheafSheafifiedQuotient j)
    (nativeActualModulePresheafSheafifiedQuotient_condition j)

theorem nativeActualModulePresheafCokernelLiteralToSheafify_fac (j : E ⟶ I) :
    (cokernel.π j).val ≫ (nativeActualModulePresheafCokernelLiteralToSheafify j).val =
      cokernel.π j.val ≫ nativeActualModulePresheafCokernelSheafifyUnit j :=
  congrArg (fun k : I ⟶ nativeActualModulePresheafCokernelSheafified j => k.val)
    (cokernel.π_desc j (nativeActualModulePresheafSheafifiedQuotient j)
      (nativeActualModulePresheafSheafifiedQuotient_condition j))

theorem nativeActualModulePresheafCokernelLiteralToSheafify_comp (j : E ⟶ I) :
    nativeActualModulePresheafCokernelLiteralToSheafify j ≫
      nativeActualModulePresheafCokernelSheafifyToLiteral j = 𝟙 (cokernel j) := by
  apply (cancel_epi (cokernel.π j)).1
  apply SheafOfModules.hom_ext
  change (cokernel.π j).val ≫ (nativeActualModulePresheafCokernelLiteralToSheafify j).val ≫
    (nativeActualModulePresheafCokernelSheafifyToLiteral j).val =
    (cokernel.π j).val ≫ 𝟙 (cokernel j).val
  rw [Category.comp_id, ← Category.assoc, nativeActualModulePresheafCokernelLiteralToSheafify_fac,
    Category.assoc, nativeActualModulePresheafCokernelSheafifyToLiteral_quotientFac]

#print axioms nativeActualModulePresheafCokernelLiteralToSheafify
#print axioms nativeActualModulePresheafCokernelLiteralToSheafify_fac
#print axioms nativeActualModulePresheafCokernelLiteralToSheafify_comp
end HigherReconstruction.D5ActualAffine
end
