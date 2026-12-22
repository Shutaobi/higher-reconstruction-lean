import HigherReconstruction.HR67SameFFiniteCechSheafLocalDegreeZeroExact
import HigherReconstruction.HR67SameFFiniteStructureCechSheafAugmentationMono
import D5ActualModuleSectionsGluing
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-! Glue the local lifts of actual Čech degree-zero cycles and identify
the literal kernel of the first sheaf differential with O_X by the
original augmentation. The inverse is a morphism in X.Modules.
Neither exactness of f_* nor any derived comparison is used. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u

variable (X : Scheme.{u}) [CompactSpace X]

private abbrev cechZeroD := nativeSameFFiniteStructureCechSheafDifferential X 0
private abbrev cechZeroA := nativeSameFFiniteStructureCechSheafAugmentation X

omit [CompactSpace X] in
private theorem cechZeroKernel_restrict {A B : X.Modules} (m : A ⟶ B)
    (U V : X.Opens) (h : V ≤ U) (x : chartSections U A) :
    (m.val.app (op V)).hom (nativeActualSectionsRestriction U V h A x) =
      nativeActualSectionsRestriction U V h B ((m.val.app (op U)).hom x) := by
  let n := (PresheafOfModules.toPresheaf X.ringCatSheaf.val).map m.val
  exact congrArg
    (fun g : A.val.presheaf.obj (op U) ⟶ B.val.presheaf.obj (op V) => g x)
    (n.naturality ((homOfLE h).op))

theorem nativeSameFFiniteCechSheafDegreeZeroExact (W : X.Opens)
    (z : chartSections W (nativeSameFFiniteStructureCechSheafCochains X 0))
    (hz : ((cechZeroD X).val.app (op W)).hom z = 0) :
    ∃ y : chartSections W (nativeStructureModule X), ((cechZeroA X).val.app (op W)).hom y = z := by
  let O := nativeStructureModule X
  let C := nativeSameFFiniteStructureCechSheafCochains X 0
  let C₁ := nativeSameFFiniteStructureCechSheafCochains X 1
  let A := cechZeroA X
  let D := cechZeroD X
  let I := Fin (nativeSameFFiniteAffineSize X)
  let V (i : I) := W ⊓ nativeSameFFiniteAffineOpen X i
  let inc (i : I) : V i ≤ W := inf_le_left
  have cover : W ≤ ⨆ i, V i := by
    intro p hp
    have h : p ∈ (⨆ i, nativeSameFFiniteAffineOpen X i) := by
      rw [nativeSameFFiniteAffineOpen_iSup]
      exact Set.mem_univ p
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ⟨hp, hi⟩⟩
  let zV (i : I) := nativeActualSectionsRestriction W (V i) (inc i) C z
  change (D.val.app (op W)).hom z = 0 at hz
  have closed (i : I) : (D.val.app (op (V i))).hom (zV i) = 0 := by
    change (D.val.app (op (V i))).hom (nativeActualSectionsRestriction W (V i) (inc i) C z) = 0
    calc
      _ = nativeActualSectionsRestriction W (V i) (inc i) C₁ ((D.val.app (op W)).hom z) :=
        cechZeroKernel_restrict X D W (V i) (inc i) z
      _ = nativeActualSectionsRestriction W (V i) (inc i) C₁ 0 :=
        congrArg (fun t : chartSections W C₁ => nativeActualSectionsRestriction W (V i) (inc i) C₁ t) hz
      _ = _ := map_zero (C₁.val.map (homOfLE (inc i)).op).hom
  have ex (i : I) : ∃ y : chartSections (V i) O, (A.val.app (op (V i))).hom y = zV i :=
    nativeSameFFiniteCechSheafLocalDegreeZeroExact X (V i) i inf_le_right (zV i) (closed i)
  let yV (i : I) := Classical.choose (ex i)
  have yV_read (i : I) : (A.val.app (op (V i))).hom (yV i) = zV i :=
    Classical.choose_spec (ex i)
  have compatible (i j : I) :
      nativeActualSectionsRestriction (V i) (V i ⊓ V j) inf_le_left O (yV i) =
        nativeActualSectionsRestriction (V j) (V i ⊓ V j) inf_le_right O (yV j) := by
    let P := V i ⊓ V j
    let hi : P ≤ V i := inf_le_left
    let hj : P ≤ V j := inf_le_right
    apply nativeSameFFiniteStructureCechSheafAugmentation_app_injective X P
    calc
      _ = nativeActualSectionsRestriction (V i) P hi C ((A.val.app (op (V i))).hom (yV i)) :=
        cechZeroKernel_restrict X A (V i) P hi (yV i)
      _ = nativeActualSectionsRestriction (V i) P hi C (zV i) := by rw [yV_read i]
      _ = nativeActualSectionsRestriction W P (hi.trans (inc i)) C z :=
        (nativeActualSectionsRestriction_comp_apply W (V i) P (inc i) hi C z).symm
      _ = nativeActualSectionsRestriction W P (hj.trans (inc j)) C z := rfl
      _ = nativeActualSectionsRestriction (V j) P hj C (zV j) :=
        nativeActualSectionsRestriction_comp_apply W (V j) P (inc j) hj C z
      _ = nativeActualSectionsRestriction (V j) P hj C ((A.val.app (op (V j))).hom (yV j)) := by
        rw [yV_read j]
      _ = _ := (cechZeroKernel_restrict X A (V j) P hj (yV j)).symm
  obtain ⟨y, hy, _⟩ := nativeActualModuleSections_glue_unique O V W inc cover yV compatible
  refine ⟨y, nativeActualModuleSections_eq_of_restrictions C V W inc cover _ z ?_⟩
  intro i
  calc
    _ = (A.val.app (op (V i))).hom (nativeActualSectionsRestriction W (V i) (inc i) O y) :=
      (cechZeroKernel_restrict X A W (V i) (inc i) y).symm
    _ = (A.val.app (op (V i))).hom (yV i) := by rw [hy i]
    _ = _ := yV_read i

def nativeSameFFiniteCechSheafAugmentToZeroKernel :
    nativeStructureModule X ⟶ kernel (cechZeroD X) :=
  kernel.lift (cechZeroD X) (cechZeroA X) (nativeSameFFiniteStructureCechSheafAugmentation_comp_zero X)

theorem nativeSameFFiniteCechSheafAugmentToZeroKernel_ι :
    nativeSameFFiniteCechSheafAugmentToZeroKernel X ≫ kernel.ι (cechZeroD X) = cechZeroA X :=
  kernel.lift_ι _ _ _

private theorem cechZeroKernel_inclusion_injective (W : X.Opens) :
    Function.Injective (((kernel.ι (cechZeroD X)).val.app (op W)).hom) := by
  let D := cechZeroD X
  let G : X.Modules ⥤ ModuleCat.{u} (X.ringCatSheaf.val.obj (op W)) :=
    SheafOfModules.evaluation X.ringCatSheaf (op W)
  letI : G.Additive := inferInstanceAs
    ((SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.evaluation X.ringCatSheaf.val (op W)).Additive)
  letI : PreservesFiniteLimits G := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op W)))
  let C : KernelFork (G.map D) := KernelFork.ofι (G.map (kernel.ι D)) (by
    rw [← G.map_comp, kernel.condition, G.map_zero])
  let P : IsLimit C := isLimitOfHasKernelOfPreservesLimit G D
  exact (ModuleCat.mono_iff_injective C.ι).mp (Fork.IsLimit.mono P)

theorem nativeSameFFiniteCechSheafAugmentToZeroKernel_app_bijective (W : X.Opens) :
    Function.Bijective (((nativeSameFFiniteCechSheafAugmentToZeroKernel X).val.app (op W)).hom) := by
  let D := cechZeroD X
  let A := cechZeroA X
  let j := nativeSameFFiniteCechSheafAugmentToZeroKernel X
  let i := kernel.ι D
  have read (y : chartSections W (nativeStructureModule X)) :
      (i.val.app (op W)).hom ((j.val.app (op W)).hom y) = (A.val.app (op W)).hom y :=
    congrArg (fun m : nativeStructureModule X ⟶ nativeSameFFiniteStructureCechSheafCochains X 0 =>
      (m.val.app (op W)).hom y) (nativeSameFFiniteCechSheafAugmentToZeroKernel_ι X)
  constructor
  · intro y y' h
    apply nativeSameFFiniteStructureCechSheafAugmentation_app_injective X W
    exact (read y).symm.trans
      ((congrArg (fun z : chartSections W (kernel D) => (i.val.app (op W)).hom z) h).trans (read y'))
  · intro z
    let x := (i.val.app (op W)).hom z
    have hx : (D.val.app (op W)).hom x = 0 :=
      congrArg (fun m : kernel D ⟶ nativeSameFFiniteStructureCechSheafCochains X 1 =>
        (m.val.app (op W)).hom z) (kernel.condition D)
    obtain ⟨y, hy⟩ := nativeSameFFiniteCechSheafDegreeZeroExact X W x hx
    exact ⟨y, cechZeroKernel_inclusion_injective X W ((read y).trans hy)⟩

def nativeSameFFiniteCechSheafAugmentationZeroKernelIso :
    nativeStructureModule X ≅ kernel (cechZeroD X) := by
  let O := nativeStructureModule X
  let K := kernel (cechZeroD X)
  let j := nativeSameFFiniteCechSheafAugmentToZeroKernel X
  let eV (W : X.Opensᵒᵖ) : O.val.obj W ≅ K.val.obj W :=
    (LinearEquiv.ofBijective (j.val.app W).hom
      (nativeSameFFiniteCechSheafAugmentToZeroKernel_app_bijective X W.unop)).toModuleIso
  have heV (W : X.Opensᵒᵖ) : (eV W).hom = j.val.app W := by
    apply ModuleCat.hom_ext
    rfl
  let e : O.val ≅ K.val := PresheafOfModules.isoMk eV (by
    intro U V h
    rw [heV U, heV V]
    exact j.val.naturality h)
  have he : e.hom = j.val := PresheafOfModules.hom_ext (fun W => heV W)
  exact
    { hom := j
      inv := ⟨e.inv⟩
      hom_inv_id := by
        apply SheafOfModules.hom_ext
        change j.val ≫ e.inv = 𝟙 O.val
        rw [← he, e.hom_inv_id]
      inv_hom_id := by
        apply SheafOfModules.hom_ext
        change e.inv ≫ j.val = 𝟙 K.val
        rw [← he, e.inv_hom_id] }

def nativeSameFFiniteCechSheafZeroKernelToAugmentation :
    kernel (cechZeroD X) ⟶ nativeStructureModule X :=
  (nativeSameFFiniteCechSheafAugmentationZeroKernelIso X).inv

theorem nativeSameFFiniteCechSheafZeroKernelToAugmentation_comp :
    nativeSameFFiniteCechSheafZeroKernelToAugmentation X ≫ cechZeroA X = kernel.ι (cechZeroD X) := by
  let E := nativeSameFFiniteCechSheafAugmentationZeroKernelIso X
  let i := kernel.ι (cechZeroD X)
  change E.inv ≫ cechZeroA X = i
  calc
    _ = E.inv ≫ (E.hom ≫ i) := congrArg
      (fun f : nativeStructureModule X ⟶ nativeSameFFiniteStructureCechSheafCochains X 0 =>
        E.inv ≫ f) (nativeSameFFiniteCechSheafAugmentToZeroKernel_ι X).symm
    _ = _ := by rw [← Category.assoc, E.inv_hom_id, Category.id_comp]

#print axioms nativeSameFFiniteCechSheafDegreeZeroExact
#print axioms nativeSameFFiniteCechSheafAugmentToZeroKernel_app_bijective
#print axioms nativeSameFFiniteCechSheafZeroKernelToAugmentation_comp
end HigherReconstruction.D5ActualAffine
end
