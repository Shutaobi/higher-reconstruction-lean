import D5ActualContractionGlobalFreeSplit

/-! The kernel in the original contraction's global coordinates is
literally the kernel of its original section projection. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}
variable (π : X ⟶ Spec R) (topIso : IsIso π.appTop)
variable {T : X.Modules} (j : nativeStructureModule X ⟶ T)
  (p : T ⟶ nativeStructureModule X) (split : j ≫ p = 𝟙 _)

theorem nativeActualContractionGlobalFreeProj_eq_zero_iff
    (x : NativeActualGlobalSections T) :
    let a := nativeActualContractionGammaHom π
    letI : Module R (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule a T
    let F := nativeActualContractionGlobalFreeSplit π topIso j p split
    F.proj x = 0 ↔ nativeActualGlobalSectionBaseMap a p x = 0 := by
  let a := nativeActualContractionGammaHom π
  let L := nativeActualContractionGlobalStructureLinearEquiv π topIso
  let y := nativeActualGlobalSectionBaseMap a p x
  change L.symm y = 0 ↔ y = 0
  constructor
  · intro h
    have h' := congrArg (fun z : R => L z) h
    simpa only [LinearEquiv.apply_symm_apply, map_zero] using h'
  · intro h
    rw [h, map_zero]

#print axioms nativeActualContractionGlobalFreeProj_eq_zero_iff
end HigherReconstruction.D5ActualAffine
end
