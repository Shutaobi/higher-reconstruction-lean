import HigherReconstruction.HR67SameFOriginalCechToChosenResolutionZero
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-! The actual direct image preserves the kernel of the supplied first
resolution differential, with its literal inclusion. This is checked
on the same preimage opens and the same module-valued evaluations.
In particular the original augmentation's unit has the prescribed
read in the actual evaluated kernel before any derived comparison. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u

private theorem actualResolutionKernelSectionData {X : Scheme.{u}} {A B : X.Modules}
    (d : A ⟶ B) (W : X.Opens) :
    Function.Injective (((kernel.ι d).val.app (op W)).hom) ∧
      ∀ (x : chartSections W A), (d.val.app (op W)).hom x = 0 →
        ∃ y : chartSections W (kernel d), ((kernel.ι d).val.app (op W)).hom y = x := by
  let G : X.Modules ⥤ ModuleCat.{u} (X.ringCatSheaf.val.obj (op W)) :=
    SheafOfModules.evaluation X.ringCatSheaf (op W)
  letI : G.Additive := inferInstanceAs
    ((SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.evaluation X.ringCatSheaf.val (op W)).Additive)
  letI : PreservesFiniteLimits G := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op W)))
  let C : KernelFork (G.map d) := KernelFork.ofι (G.map (kernel.ι d)) (by
    rw [← G.map_comp, kernel.condition, G.map_zero])
  let P : IsLimit C := isLimitOfHasKernelOfPreservesLimit G d
  refine ⟨(ModuleCat.mono_iff_injective C.ι).mp (Fork.IsLimit.mono P), ?_⟩
  intro x hx
  let Q := ModuleCat.kernelCone (G.map d)
  let D := ModuleCat.kernelIsLimit (G.map d)
  let E : C.pt ≅ Q.pt := IsLimit.conePointUniqueUpToIso P D
  let x₀ : LinearMap.ker (G.map d).hom := ⟨x, hx⟩
  let xQ : Q.pt := x₀
  let y : chartSections W (kernel d) := E.inv.hom xQ
  have hE : E.inv ≫ C.ι = Q.ι := P.fac Q WalkingParallelPair.zero
  have read : ((kernel.ι d).val.app (op W)).hom y = Q.ι.hom xQ :=
    DFunLike.congr_fun (congrArg (fun m : Q.pt ⟶ G.obj A => m.hom) hE) xQ
  exact ⟨y, read.trans (show Q.ι.hom xQ = x by rfl)⟩

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)
variable {I₀ I₁ : X.Modules} (dI : I₀ ⟶ I₁)

def nativeSameFOriginalPushedResolutionZeroKernelMap :
    (nativeSameFActualModuleDirectImageFunctor f).obj (kernel dI) ⟶
      kernel ((nativeSameFActualModuleDirectImageFunctor f).map dI) := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  exact kernel.lift (F.map dI) (F.map (kernel.ι dI)) (by
    rw [← F.map_comp, kernel.condition, F.map_zero])

theorem nativeSameFOriginalPushedResolutionZeroKernelMap_ι :
    nativeSameFOriginalPushedResolutionZeroKernelMap f dI ≫
        kernel.ι ((nativeSameFActualModuleDirectImageFunctor f).map dI) =
      (nativeSameFActualModuleDirectImageFunctor f).map (kernel.ι dI) :=
  kernel.lift_ι _ _ _

theorem nativeSameFOriginalPushedResolutionZeroKernelMap_app_bijective (W : (Spec R).Opens) :
    Function.Bijective (((nativeSameFOriginalPushedResolutionZeroKernelMap f dI).val.app (op W)).hom) := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  let U := f ⁻¹ᵁ W
  let i := kernel.ι dI
  let j := kernel.ι (F.map dI)
  let q := nativeSameFOriginalPushedResolutionZeroKernelMap f dI
  have read (y : chartSections U (kernel dI)) :
      (j.val.app (op W)).hom ((q.val.app (op W)).hom y) = (i.val.app (op U)).hom y := by
    calc
      _ = ((F.map i).val.app (op W)).hom y :=
        congrArg (fun a : F.obj (kernel dI) ⟶ F.obj I₀ => (a.val.app (op W)).hom y)
          (nativeSameFOriginalPushedResolutionZeroKernelMap_ι f dI)
      _ = _ := nativeSameFActualModuleDirectImageFunctor_map_app f i W y
  have src := actualResolutionKernelSectionData dI U
  have tgt := actualResolutionKernelSectionData (F.map dI) W
  constructor
  · intro x y h
    apply src.1
    exact (read x).symm.trans ((congrArg (fun z : chartSections W (kernel (F.map dI)) =>
      (j.val.app (op W)).hom z) h).trans (read y))
  · intro z
    let x : chartSections U I₀ := (j.val.app (op W)).hom z
    have hz : ((F.map dI).val.app (op W)).hom x = 0 :=
      congrArg (fun a : kernel (F.map dI) ⟶ F.obj I₁ => (a.val.app (op W)).hom z)
        (kernel.condition (F.map dI))
    have hx : (dI.val.app (op U)).hom x = 0 :=
      (nativeSameFActualModuleDirectImageFunctor_map_app f dI W x).symm.trans hz
    obtain ⟨y, hy⟩ := src.2 x hx
    exact ⟨y, tgt.1 ((read y).trans hy)⟩

def nativeSameFOriginalPushedResolutionZeroKernelIso :
    (nativeSameFActualModuleDirectImageFunctor f).obj (kernel dI) ≅
      kernel ((nativeSameFActualModuleDirectImageFunctor f).map dI) := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  let A := F.obj (kernel dI)
  let B := kernel (F.map dI)
  let q := nativeSameFOriginalPushedResolutionZeroKernelMap f dI
  let eW (W : (Spec R).Opensᵒᵖ) : A.val.obj W ≅ B.val.obj W :=
    (LinearEquiv.ofBijective (q.val.app W).hom
      (nativeSameFOriginalPushedResolutionZeroKernelMap_app_bijective f dI W.unop)).toModuleIso
  have heW (W : (Spec R).Opensᵒᵖ) : (eW W).hom = q.val.app W := by
    apply ModuleCat.hom_ext
    rfl
  let E : A.val ≅ B.val := PresheafOfModules.isoMk eW (by
    intro U V k
    rw [heW U, heW V]
    exact q.val.naturality k)
  have hE : E.hom = q.val := PresheafOfModules.hom_ext (fun W => heW W)
  exact
    { hom := q
      inv := ⟨E.inv⟩
      hom_inv_id := by
        apply SheafOfModules.hom_ext
        change q.val ≫ E.inv = 𝟙 A.val
        rw [← hE, E.hom_inv_id]
      inv_hom_id := by
        apply SheafOfModules.hom_ext
        change E.inv ≫ q.val = 𝟙 B.val
        rw [← hE, E.inv_hom_id] }

variable [CompactSpace X] [Injective I₀]
  (i₀ : nativeStructureModule X ⟶ I₀) (hi : i₀ ≫ dI = 0)

theorem nativeSameFOriginalPushedResolutionZeroKernel_unit :
    let F := nativeSameFActualModuleDirectImageFunctor f
    let u := (nativeActualRelativeStructureUnit f).toDirectImageHom
    (u ≫ F.map (kernel.lift dI i₀ hi) ≫ (nativeSameFOriginalPushedResolutionZeroKernelIso f dI).hom) ≫
        kernel.ι (F.map dI) =
      nativeSameFFiniteStructureCechBaseSheafAugmentation f ≫
        F.map (nativeSameFOriginalCechToChosenResolutionZero X i₀) := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  let u := (nativeActualRelativeStructureUnit f).toDirectImageHom
  let k := kernel.lift dI i₀ hi
  let q := nativeSameFOriginalPushedResolutionZeroKernelMap f dI
  change (u ≫ F.map k ≫ q) ≫ kernel.ι (F.map dI) =
    nativeSameFFiniteStructureCechBaseSheafAugmentation f ≫
      F.map (nativeSameFOriginalCechToChosenResolutionZero X i₀)
  calc
    _ = u ≫ (F.map k ≫ (q ≫ kernel.ι (F.map dI))) := by simp only [Category.assoc]
    _ = u ≫ (F.map k ≫ F.map (kernel.ι dI)) := by
      rw [nativeSameFOriginalPushedResolutionZeroKernelMap_ι]
    _ = u ≫ F.map i₀ := by rw [← F.map_comp, kernel.lift_ι]
    _ = _ := (nativeSameFOriginalCechToChosenResolutionZero_baseUnit X i₀ f).symm

#print axioms nativeSameFOriginalPushedResolutionZeroKernelMap_app_bijective
#print axioms nativeSameFOriginalPushedResolutionZeroKernelIso
#print axioms nativeSameFOriginalPushedResolutionZeroKernel_unit
end HigherReconstruction.D5ActualAffine
end
