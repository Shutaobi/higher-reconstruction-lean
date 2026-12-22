import HigherReconstruction.HR67SameFFiniteCechSheafLocalDegreeOneExact
import HigherReconstruction.HR67SameFFiniteCechSheafOneKernel
import HigherReconstruction.HR67SameFFiniteAffineCechCover
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-! The actual Čech boundary onto the actual degree-one sheaf kernel
is locally surjective, hence epi. The covers in this proof are exactly
W ∩ U_e for the finite chart opens already chosen for X. This is sheaf
exactness on X at C¹, not exactness of global sections or a claim about
higher direct image. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u

variable (X : Scheme.{u}) [CompactSpace X]

theorem nativeSameFFiniteCechSheafBoundaryToOneKernel_app_surjective
    (W : X.Opens) (e : Fin (nativeSameFFiniteAffineSize X))
    (he : W ≤ nativeSameFFiniteAffineOpen X e) :
    Function.Surjective (((nativeSameFFiniteCechSheafBoundaryToOneKernel X).val.app (op W)).hom) := by
  let d := nativeSameFFiniteStructureCechSheafDifferential X 1
  let C₀ := nativeSameFFiniteStructureCechSheafCochains X 0
  let C₁ := nativeSameFFiniteStructureCechSheafCochains X 1
  let C₂ := nativeSameFFiniteStructureCechSheafCochains X 2
  let i := kernel.ι d
  let q := nativeSameFFiniteCechSheafBoundaryToOneKernel X
  intro z
  let x : chartSections W C₁ := (i.val.app (op W)).hom z
  have h : (d.val.app (op W)).hom x = 0 :=
    DFunLike.congr_fun
      (congrArg (fun m : kernel d ⟶ C₂ => (m.val.app (op W)).hom) (kernel.condition d)) z
  obtain ⟨y, hy⟩ := nativeSameFFiniteCechSheafLocalDegreeOneExact X W e he x h
  refine ⟨y, nativeSameFFiniteCechSheafOneKernel_ι_app_injective X W ?_⟩
  have hq : (i.val.app (op W)).hom ((q.val.app (op W)).hom y) =
      ((nativeSameFFiniteStructureCechSheafDifferential X 0).val.app (op W)).hom y :=
    DFunLike.congr_fun
      (congrArg (fun m : C₀ ⟶ C₁ => (m.val.app (op W)).hom)
        (nativeSameFFiniteCechSheafBoundaryToOneKernel_ι X)) y
  exact hq.trans hy

theorem nativeSameFFiniteCechSheafBoundaryToOneKernel_epi :
    Epi (nativeSameFFiniteCechSheafBoundaryToOneKernel X) := by
  let d := nativeSameFFiniteStructureCechSheafDifferential X 1
  let q := nativeSameFFiniteCechSheafBoundaryToOneKernel X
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
    obtain ⟨y, hy⟩ := nativeSameFFiniteCechSheafBoundaryToOneKernel_app_surjective
      X W e inf_le_right zW
    refine ⟨W, j, ?_, ⟨hp, hpe⟩⟩
    exact ⟨y, hy⟩
  exact F.epi_of_epi_map (show Epi (F.map q) from inferInstance)

#print axioms nativeSameFFiniteCechSheafBoundaryToOneKernel_app_surjective
#print axioms nativeSameFFiniteCechSheafBoundaryToOneKernel_epi
end HigherReconstruction.D5ActualAffine
end
