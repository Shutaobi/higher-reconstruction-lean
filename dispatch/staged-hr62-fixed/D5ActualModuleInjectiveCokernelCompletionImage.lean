import D5ActualModuleInjectiveCokernelCompletionSplice

/-! The image of each completed differential is the very same mono
as the kernel of the next differential. Its image property uses
the original quotient universal property. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveCokernelColumn
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {X : Scheme.{u}} {E : X.Modules} [EnoughInjectives X.Modules]
variable (P : NativeActualModuleInjectiveCokernelColumn E)

def completionMonoFactorisation (n : ℕ) : MonoFactorisation (P.completionDifferential n) where
  I := (P.completionStage (n + 1)).1
  m := (P.completionStage (n + 1)).2.f
  m_mono := (P.completionStage (n + 1)).2.mono
  e := P.completionQuotient n
  fac := rfl

private def completionImageLift (n : ℕ) (F : MonoFactorisation (P.completionDifferential n)) :
    { l : (P.completionStage (n + 1)).1 ⟶ F.I // P.completionQuotient n ≫ l = F.e } := by
  have hF : (P.completionStage n).2.f ≫ F.e = 0 := by
    apply (cancel_mono F.m).1
    rw [Category.assoc, F.fac, zero_comp]
    exact P.completionPresentation_comp_d n
  exact CokernelCofork.IsColimit.desc' (P.completionCofork_isColimit n) F.e hF

def completionMonoFactorisation_isImage (n : ℕ) : IsImage (P.completionMonoFactorisation n) where
  lift F := (P.completionImageLift n F).1
  lift_fac F := by
    letI : Epi (P.completionQuotient n) := P.completionQuotient_epi n
    apply (cancel_epi (P.completionQuotient n)).1
    let l := P.completionImageLift n F
    change P.completionQuotient n ≫ l.1 ≫ F.m = P.completionDifferential n
    calc
      _ = (P.completionQuotient n ≫ l.1) ≫ F.m := (Category.assoc _ _ _).symm
      _ = F.e ≫ F.m := congrArg (fun g : (P.completionStage n).2.J ⟶ F.I => g ≫ F.m) l.2
      _ = _ := F.fac

def completionImageKernelCertificate (n : ℕ) :
    IsImage (P.completionMonoFactorisation n) ×
      IsLimit (KernelFork.ofι (P.completionMonoFactorisation n).m
        (P.completionPresentation_comp_d (n + 1))) :=
  ⟨P.completionMonoFactorisation_isImage n, P.completionPresentationKernelOnDifferential (n + 1)⟩

#print axioms completionMonoFactorisation
#print axioms completionMonoFactorisation_isImage
#print axioms completionImageKernelCertificate
end HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveCokernelColumn
end
