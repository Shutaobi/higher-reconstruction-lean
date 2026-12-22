import HigherReconstruction.HR67SameFFiniteCechSheafPositiveKernelEpi
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Images

/-! Exactness at each actual positive degree of the original sheaf
Čech sequence, stated in the available native image/kernel API. The
image comparison has the literal kernel inclusion and the canonical
boundary-to-kernel factor, proved epi by the original chart cuts.
No comparison with a complex of global sections or Rf_* is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable (X : Scheme.{u}) [CompactSpace X] (n : ℕ)

private def nativeSameFFiniteCechPositiveBoundaryFactor :
    MonoFactorisation (nativeSameFFiniteStructureCechSheafDifferential X n) where
  I := kernel (nativeSameFFiniteStructureCechSheafDifferential X (n + 1))
  m := kernel.ι (nativeSameFFiniteStructureCechSheafDifferential X (n + 1))
  m_mono := inferInstance
  e := nativeSameFFiniteCechSheafBoundaryToPositiveKernel X n
  fac := nativeSameFFiniteCechSheafBoundaryToPositiveKernel_ι X n

private def nativeSameFFiniteCechPositiveBoundary_isImage :
    IsImage (nativeSameFFiniteCechPositiveBoundaryFactor X n) := by
  let d := nativeSameFFiniteStructureCechSheafDifferential X n
  let F : MonoFactorisation d := nativeSameFFiniteCechPositiveBoundaryFactor X n
  change IsImage F
  letI : Epi F.e := nativeSameFFiniteCechSheafBoundaryToPositiveKernel_epi X n
  have hz (G : MonoFactorisation d) : kernel.ι F.e ≫ G.e = 0 := by
    apply (cancel_mono G.m).1
    calc
      (kernel.ι F.e ≫ G.e) ≫ G.m = kernel.ι F.e ≫ d := by
        rw [Category.assoc, G.fac]
      _ = kernel.ι F.e ≫ (F.e ≫ F.m) := congrArg (fun u => kernel.ι F.e ≫ u) F.fac.symm
      _ = (kernel.ι F.e ≫ F.e) ≫ F.m := (Category.assoc _ _ _).symm
      _ = 0 ≫ F.m := congrArg (fun u => u ≫ F.m) (kernel.condition F.e)
      _ = 0 ≫ G.m := (Limits.zero_comp _ _).trans (Limits.zero_comp _ _).symm
  refine { lift := fun G => Abelian.epiDesc F.e G.e (hz G), lift_fac := ?_ }
  intro G
  apply (cancel_epi F.e).1
  rw [← Category.assoc, Abelian.comp_epiDesc, G.fac, F.fac]

def nativeSameFFiniteCechSheafPositiveImageKernelIso :
    image (nativeSameFFiniteStructureCechSheafDifferential X n) ≅
      kernel (nativeSameFFiniteStructureCechSheafDifferential X (n + 1)) :=
  IsImage.isoExt (Image.isImage _) (nativeSameFFiniteCechPositiveBoundary_isImage X n)

theorem nativeSameFFiniteCechSheafPositiveImageKernelIso_ι :
    (nativeSameFFiniteCechSheafPositiveImageKernelIso X n).hom ≫
        kernel.ι (nativeSameFFiniteStructureCechSheafDifferential X (n + 1)) =
      image.ι (nativeSameFFiniteStructureCechSheafDifferential X n) :=
  IsImage.isoExt_hom_m (Image.isImage _) (nativeSameFFiniteCechPositiveBoundary_isImage X n)

theorem nativeSameFFiniteCechSheafPositiveImageKernelIso_boundary :
    factorThruImage (nativeSameFFiniteStructureCechSheafDifferential X n) ≫
        (nativeSameFFiniteCechSheafPositiveImageKernelIso X n).hom =
      nativeSameFFiniteCechSheafBoundaryToPositiveKernel X n :=
  IsImage.e_isoExt_hom (Image.isImage _) (nativeSameFFiniteCechPositiveBoundary_isImage X n)

#print axioms nativeSameFFiniteCechSheafPositiveImageKernelIso_ι
#print axioms nativeSameFFiniteCechSheafPositiveImageKernelIso_boundary
end HigherReconstruction.D5ActualAffine
end
