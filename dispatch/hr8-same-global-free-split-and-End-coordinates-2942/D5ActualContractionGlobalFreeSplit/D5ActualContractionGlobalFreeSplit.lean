import D5ActualFreeSectionSplitProduct
import D5ActualGlobalSectionBaseMap
import D5ActualContractionGammaHomNaturality

/-! Normalize the actual original O-summand on global sections for
the exact contraction whose top structure map is an isomorphism.
The free coefficient is R via that literal Γ map, and the nonfree
part is the kernel of the actual global original projection. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

def nativeActualContractionGlobalStructureLinearEquiv (π : X ⟶ Spec R) (topIso : IsIso π.appTop) :
    letI : Module R (NativeActualGlobalSections (nativeStructureModule X)) :=
      nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) (nativeStructureModule X)
    R ≃ₗ[R] NativeActualGlobalSections (nativeStructureModule X) := by
  letI : Module R (NativeActualGlobalSections (nativeStructureModule X)) :=
    nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) (nativeStructureModule X)
  let e := nativeActualContractionGammaEquivOfTop π topIso
  exact
    { toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_add' := e.map_add
      map_smul' := fun r x => by
        change e (r * x) = nativeActualContractionGammaHom π r * e x
        exact map_mul e r x }

theorem nativeActualContractionGlobalStructureLinearEquiv_one (π : X ⟶ Spec R) (topIso : IsIso π.appTop) :
    nativeActualContractionGlobalStructureLinearEquiv π topIso (1 : R) =
      (1 : chartRing (⊤ : X.Opens)) :=
  map_one (nativeActualContractionGammaEquivOfTop π topIso)

def nativeActualContractionGlobalFreeSplit (π : X ⟶ Spec R) (topIso : IsIso π.appTop)
    {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) :
    letI : Module R (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) T
    NativeActualFreeSectionSplit R (NativeActualGlobalSections T) := by
  let a := nativeActualContractionGammaHom π
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Module R (NativeActualGlobalSections (nativeStructureModule X)) :=
    nativeActualGlobalSectionBaseModule a (nativeStructureModule X)
  let e := nativeActualContractionGlobalStructureLinearEquiv π topIso
  refine ⟨(nativeActualGlobalSectionBaseMap a j).comp e.toLinearMap,
    e.symm.toLinearMap.comp (nativeActualGlobalSectionBaseMap a p), ?_⟩
  intro r
  change e.symm (nativeActualGlobalSectionBaseMap a p (nativeActualGlobalSectionBaseMap a j (e r))) = r
  rw [← nativeActualGlobalSectionBaseMap_comp_apply a j p, split]
  exact e.symm_apply_apply r

theorem nativeActualContractionGlobalFreeSplit_reads_unit (π : X ⟶ Spec R) (topIso : IsIso π.appTop)
    {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) :
    letI : Module R (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) T
    (nativeActualContractionGlobalFreeSplit π topIso j p split).inc (1 : R) =
      j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens)) := by
  change nativeActualGlobalSectionBaseMap (nativeActualContractionGammaHom π) j
    (nativeActualContractionGlobalStructureLinearEquiv π topIso (1 : R)) = _
  rw [nativeActualContractionGlobalStructureLinearEquiv_one]
  rfl

#print axioms nativeActualContractionGlobalStructureLinearEquiv_one
#print axioms nativeActualContractionGlobalFreeSplit
#print axioms nativeActualContractionGlobalFreeSplit_reads_unit
end HigherReconstruction.D5ActualAffine
end
