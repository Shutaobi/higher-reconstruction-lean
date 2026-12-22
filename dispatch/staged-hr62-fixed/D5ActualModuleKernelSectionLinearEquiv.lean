import D5ActualModuleKernelSectionPreimage
import D5ActualModuleMonoSectionInjectivity

/-! The exact native kernel sheaf on an actual open is its
section-module kernel. Its projection is the original kernel
inclusion, compatibly with every actual restriction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} {M N : X.Modules}

def nativeActualModuleKernel_sectionToLinearKernel (g : M ⟶ N) (W : X.Opens) :
    chartSections W (kernel g) →ₗ[chartRing W] LinearMap.ker (g.val.app (op W)).hom :=
  ((kernel.ι g).val.app (op W)).hom.codRestrict _ (fun x => by
    change g.val.app (op W) ((kernel.ι g).val.app (op W) x) = 0
    exact congrArg (fun f : kernel g ⟶ N => f.val.app (op W) x) (kernel.condition g))

def nativeActualModuleKernel_sectionEquiv (g : M ⟶ N) (W : X.Opens) :
    chartSections W (kernel g) ≃ₗ[chartRing W] LinearMap.ker (g.val.app (op W)).hom :=
  LinearEquiv.ofBijective (nativeActualModuleKernel_sectionToLinearKernel g W) ⟨by
    intro x y h
    exact nativeActualModuleMono_sectionInjective (kernel.ι g) (op W)
      (congrArg Subtype.val h), by
    intro y
    obtain ⟨x,hx⟩ := nativeActualModuleKernel_sectionPreimage g (op W) y.val y.property
    exact ⟨x, Subtype.ext hx⟩⟩

theorem nativeActualModuleKernel_sectionEquiv_reads (g : M ⟶ N) (W : X.Opens)
    (x : chartSections W (kernel g)) :
    (nativeActualModuleKernel_sectionEquiv g W x).val = (kernel.ι g).val.app (op W) x :=
  rfl

theorem nativeActualModuleKernel_sectionEquiv_restrict (g : M ⟶ N)
    {V W : X.Opens} (h : V ≤ W) (x : chartSections W (kernel g)) :
    (nativeActualModuleKernel_sectionEquiv g V
      ((kernel g).val.map (homOfLE h).op x)).val =
      M.val.map (homOfLE h).op (nativeActualModuleKernel_sectionEquiv g W x).val :=
  PresheafOfModules.naturality_apply (kernel.ι g).val (homOfLE h).op x

#print axioms nativeActualModuleKernel_sectionEquiv
#print axioms nativeActualModuleKernel_sectionEquiv_reads
#print axioms nativeActualModuleKernel_sectionEquiv_restrict
end HigherReconstruction.D5ActualAffine
end
