import D5ActualModuleKernelSectionPreimage
import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic

/-! For the actual cokernel of a module monomorphism, sections killed by
the quotient come from the original module on that same open. This
is an ordinary kernel statement, not right-exactness of sections. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
variable {X : Scheme.{u}} {E I : X.Modules}

theorem nativeActualModuleCokernel_sectionPreimage (j : E ⟶ I) [Mono j]
    (V : X.Opensᵒᵖ) (z : chartSections V.unop I) (hz : (cokernel.π j).val.app V z = 0) :
    ∃ x : chartSections V.unop E, j.val.app V x = z := by
  let J := normalMonoOfMono j
  letI : NormalMono j := J
  let q := cokernel.π j
  let d := cokernel.desc j J.g J.w
  have hd : q ≫ d = J.g := cokernel.π_desc j J.g J.w
  have hw : kernel.ι q ≫ J.g = 0 := by
    calc
      _ = (kernel.ι q ≫ q) ≫ d := by rw [Category.assoc, hd]
      _ = 0 := by rw [kernel.condition, zero_comp]
  obtain ⟨l, hl⟩ := NormalMono.lift' j (kernel.ι q) hw
  obtain ⟨y, hy⟩ := nativeActualModuleKernel_sectionPreimage q V z hz
  refine ⟨l.val.app V y, ?_⟩
  exact (congrArg (fun a : kernel q ⟶ I => a.val.app V y) hl).trans hy

#print axioms nativeActualModuleCokernel_sectionPreimage
end HigherReconstruction.D5ActualAffine
end
