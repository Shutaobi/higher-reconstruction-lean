import D5ActualModuleKernelSectionLinearEquiv
import D5ActualSectionsEndQCLocalization
import D5ActualLinearKernelLocalizationOfReads

/-! Actual kernel localization on the same pair of opens. Only the
given ring and the two given module restrictions are used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} {M N : X.Modules}

theorem nativeActualModuleKernel_localizes_of_localizingSections
    (g : M ⟶ N) (W V : X.Opens) (h : V ≤ W)
    (p : Submonoid (X.presheaf.obj (op W)))
    (hR : NativeActualRingLocalizes W V h p)
    (hM : NativeActualModuleLocalizes W V h M p)
    (hN : NativeActualModuleLocalizes W V h N p) :
    NativeActualModuleLocalizes W V h (kernel g) p := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := X.presheaf.obj (op V)
  let K := kernel g
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : IsLocalization p D := hR
  letI : Module R (chartSections V M) := nativeActualSectionModule W V h M
  letI : Module R (chartSections V N) := nativeActualSectionModule W V h N
  letI : Module R (chartSections V K) := nativeActualSectionModule W V h K
  letI : IsScalarTower R D (chartSections V M) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R D (chartSections V N) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let qW : chartSections W M →ₗ[R] chartSections W N := (g.val.app (op W)).hom
  let qVD : chartSections V M →ₗ[D] chartSections V N := (g.val.app (op V)).hom
  let qV : chartSections V M →ₗ[R] chartSections V N := qVD.restrictScalars R
  let fM : chartSections W M →ₗ[R] chartSections V M := nativeActualSectionsRestriction W V h M
  let fN : chartSections W N →ₗ[R] chartSections V N := nativeActualSectionsRestriction W V h N
  let fK : chartSections W K →ₗ[R] chartSections V K := nativeActualSectionsRestriction W V h K
  letI : IsLocalizedModule p fM := hM
  letI : IsLocalizedModule p fN := hN
  have comm : qV.comp fM = fN.comp qW := by
    apply LinearMap.ext
    intro x
    change g.val.app (op V) (M.val.map (homOfLE h).op x) =
      N.val.map (homOfLE h).op (g.val.app (op W) x)
    exact PresheafOfModules.naturality_apply g.val (homOfLE h).op x
  let E : chartSections V K ≃ₗ[D] LinearMap.ker qVD :=
    nativeActualModuleKernel_sectionEquiv g V
  have memKer (x : chartSections V M) : x ∈ LinearMap.ker qVD ↔ x ∈ LinearMap.ker qV := Iff.rfl
  let eV : chartSections V K ≃ₗ[R] LinearMap.ker qV :=
    { toFun := fun x => ⟨(E x).val, (memKer (E x).val).mp (E x).property⟩
      invFun := fun x => E.symm ⟨x.val, (memKer x.val).mpr x.property⟩
      left_inv := E.symm_apply_apply
      right_inv := fun x => Subtype.ext
        (congrArg Subtype.val (E.apply_symm_apply ⟨x.val, (memKer x.val).mpr x.property⟩))
      map_add' := fun x y => Subtype.ext (congrArg Subtype.val (E.map_add x y))
      map_smul' := by
        intro a x
        apply Subtype.ext
        change (E ((algebraMap R D a) • x)).val = (algebraMap R D a) • (E x).val
        exact congrArg Subtype.val (E.map_smul (algebraMap R D a) x) }
  change IsLocalizedModule p fK
  exact actualKernelLocalization_of_linearReads (S := D) p fM fN qW qV comm
    (nativeActualModuleKernel_sectionEquiv g W) eV fK
    (nativeActualModuleKernel_sectionEquiv_restrict g h)

#print axioms nativeActualModuleKernel_localizes_of_localizingSections
end HigherReconstruction.D5ActualAffine
end
