import HigherReconstruction.HR67SameFFiniteStructureCechSheafProductDifferential
import HigherReconstruction.HR67SameFFiniteAffineCechCover
import D5ActualModuleSectionsGluing

/-! The exact original sheaf Čech augmentation is mono. This uses
separation on each W by the same singleton opens cut with W and the
checked open-immersion coordinates, not the top-section H⁰ result. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

variable (X : Scheme.{u}) [CompactSpace X]

theorem nativeSameFFiniteStructureCechSheafAugmentation_app_injective (W : X.Opens) :
    Function.Injective (((nativeSameFFiniteStructureCechSheafAugmentation X).val.app (op W)).hom) := by
  let O := nativeStructureModule X
  let C := nativeSameFFiniteStructureCechSheafCochains X 0
  let A := nativeSameFFiniteStructureCechSheafAugmentation X
  let U := nativeSameFFiniteAffineOpen X
  let S := Intersection (nativeSameFFiniteAffineSize X) 0
  let V (s : S) := nativeActualCechZeroOpen U s
  let L (s : S) := (V s).ι.opensRange ⊓ W
  have hV : (⨆ s : S, V s) = ⊤ :=
    nativeActualCechZeroOpen_cover U (nativeSameFFiniteAffineOpen_iSup X)
  have hL : W ≤ ⨆ s : S, L s := by
    intro p hp
    have h : p ∈ (⨆ s : S, V s) := by
      rw [hV]
      exact Set.mem_univ p
    obtain ⟨s, hs⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    have hs' : p ∈ (V s).ι.opensRange := by
      rw [Scheme.Opens.opensRange_ι]
      exact hs
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨s, ⟨hs', hp⟩⟩
  intro x y h
  refine nativeActualModuleSections_eq_of_restrictions O L W
    (fun _ => inf_le_right) hL x y ?_
  intro s
  let q := nativeSameFFiniteStructureCechSheafProj X 0 s
  let a := nativeSameFFiniteStructureCechSheafAugmentComponent X s
  let E := IsOpenImmersion.ΓIso (V s).ι W
  have read (z : chartSections W O) :
      (q.val.app (op W)).hom ((A.val.app (op W)).hom z) =
        (a.val.app (op W)).hom z :=
    congrArg (fun m : O ⟶ nativeSameFFiniteStructureCechSheafFamily X 0 s =>
      (m.val.app (op W)).hom z) (nativeSameFFiniteStructureCechSheafAugmentation_proj X s)
  have hs : (a.val.app (op W)).hom x = (a.val.app (op W)).hom y :=
    (read x).symm.trans
      ((congrArg (fun z : chartSections W C => (q.val.app (op W)).hom z) h).trans (read y))
  calc
    _ = E.hom ((a.val.app (op W)).hom x) :=
      (nativeSameFFiniteStructureCechSheafAugmentComponent_read X s W x).symm
    _ = E.hom ((a.val.app (op W)).hom y) :=
      congrArg (fun z : Γ(((V s) : Scheme), (V s).ι ⁻¹ᵁ W) => E.hom z) hs
    _ = _ := nativeSameFFiniteStructureCechSheafAugmentComponent_read X s W y

theorem nativeSameFFiniteStructureCechSheafAugmentation_mono :
    Mono (nativeSameFFiniteStructureCechSheafAugmentation X) := by
  constructor
  intro Z p q h
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (nativeSameFFiniteStructureCechSheafAugmentation_app_injective X W.unop)
    (DFunLike.congr_fun
      (congrArg (fun g : Z ⟶ nativeSameFFiniteStructureCechSheafCochains X 0 =>
        (g.val.app W).hom) h) z)

#print axioms nativeSameFFiniteStructureCechSheafAugmentation_app_injective
#print axioms nativeSameFFiniteStructureCechSheafAugmentation_mono
end HigherReconstruction.D5ActualAffine
end
