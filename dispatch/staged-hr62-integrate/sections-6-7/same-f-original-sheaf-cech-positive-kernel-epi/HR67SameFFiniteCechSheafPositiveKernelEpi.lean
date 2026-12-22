import HigherReconstruction.HR67SameFFiniteCechSheafLocalPositiveExact
import HigherReconstruction.HR67SameFFiniteCechSheafPositiveKernel
import HigherReconstruction.HR67SameFFiniteAffineCechCover
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-! The boundary into the actual original positive-degree Čech
kernel is a sheaf epimorphism. On the literal W⊆U_e it is surjective
by the original local insertion; for every germ on V use the actual
V∩U_e containing its point. No surjectivity of global sections or
claim about an arbitrary pulled-back resolution is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable (X : Scheme.{u}) [CompactSpace X] (n : ℕ)

theorem nativeSameFFiniteCechSheafBoundaryToPositiveKernel_app_surjective
    (W : X.Opens) (e : Fin (nativeSameFFiniteAffineSize X))
    (he : W ≤ nativeSameFFiniteAffineOpen X e) :
    Function.Surjective
      (((nativeSameFFiniteCechSheafBoundaryToPositiveKernel X n).val.app (op W)).hom) := by
  let d := nativeSameFFiniteStructureCechSheafDifferential X (n + 1)
  let C₀ := nativeSameFFiniteStructureCechSheafCochains X n
  let C₁ := nativeSameFFiniteStructureCechSheafCochains X (n + 1)
  let C₂ := nativeSameFFiniteStructureCechSheafCochains X ((n + 1) + 1)
  let i := kernel.ι d
  let q := nativeSameFFiniteCechSheafBoundaryToPositiveKernel X n
  intro z
  let x : chartSections W C₁ := (i.val.app (op W)).hom z
  have h : (d.val.app (op W)).hom x = 0 :=
    DFunLike.congr_fun
      (congrArg (fun m : kernel d ⟶ C₂ => (m.val.app (op W)).hom) (kernel.condition d)) z
  obtain ⟨y, hy⟩ := nativeSameFFiniteCechSheafLocalPositiveExact X W n e he x h
  refine ⟨y, nativeSameFFiniteCechSheafPositiveKernel_ι_app_injective X n W ?_⟩
  have hq : (i.val.app (op W)).hom ((q.val.app (op W)).hom y) =
      ((nativeSameFFiniteStructureCechSheafDifferential X n).val.app (op W)).hom y :=
    DFunLike.congr_fun
      (congrArg (fun m : C₀ ⟶ C₁ => (m.val.app (op W)).hom)
        (nativeSameFFiniteCechSheafBoundaryToPositiveKernel_ι X n)) y
  exact hq.trans hy

theorem nativeSameFFiniteCechSheafBoundaryToPositiveKernel_epi :
    Epi (nativeSameFFiniteCechSheafBoundaryToPositiveKernel X n) := by
  let d := nativeSameFFiniteStructureCechSheafDifferential X (n + 1)
  let q := nativeSameFFiniteCechSheafBoundaryToPositiveKernel X n
  let F : X.Modules ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
    SheafOfModules.toSheaf X.ringCatSheaf
  letI : Sheaf.IsLocallySurjective (F.map q) := by
    constructor
    intro V z p hp
    have hu : p ∈ (⨆ e, nativeSameFFiniteAffineOpen X e) := by
      rw [nativeSameFFiniteAffineOpen_iSup]
      exact Set.mem_univ p
    obtain ⟨e, hpe⟩ := TopologicalSpace.Opens.mem_iSup.mp hu
    let W := V ⊓ nativeSameFFiniteAffineOpen X e
    let j : W ⟶ V := homOfLE inf_le_left
    let zW : chartSections W (kernel d) := ((kernel d).val.map j.op).hom z
    obtain ⟨y, hy⟩ := nativeSameFFiniteCechSheafBoundaryToPositiveKernel_app_surjective
      X n W e inf_le_right zW
    refine ⟨W, j, ?_, ⟨hp, hpe⟩⟩
    exact ⟨y, hy⟩
  exact F.epi_of_epi_map (show Epi (F.map q) from inferInstance)

#print axioms nativeSameFFiniteCechSheafBoundaryToPositiveKernel_app_surjective
#print axioms nativeSameFFiniteCechSheafBoundaryToPositiveKernel_epi
end HigherReconstruction.D5ActualAffine
end
