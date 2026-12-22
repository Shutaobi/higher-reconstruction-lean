import HigherReconstruction.HR67SameFOriginalCechToChosenResolutionZero
import HigherReconstruction.HR67SameFFiniteCechSheafZeroKernel
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-! Extend the same original degree-zero comparison to the supplied
injective term I¹. The first Čech boundary out of coker α is mono
by the actual zero-kernel factor, and the only new resolution relation
used is the literal i₀ ≫ d_I⁰ = 0. The square remains a square after
the original f_*. This is not a comparison on H¹ or a derived claim. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

variable (X : Scheme.{u}) [CompactSpace X]

private abbrev resOneAlpha := nativeSameFFiniteStructureCechSheafAugmentation X
private abbrev resOneDZero := nativeSameFFiniteStructureCechSheafDifferential X 0

def nativeSameFOriginalCechBoundaryFromZeroCokernel :
    cokernel (resOneAlpha X) ⟶ nativeSameFFiniteStructureCechSheafCochains X 1 :=
  cokernel.desc (resOneAlpha X) (resOneDZero X)
    (nativeSameFFiniteStructureCechSheafAugmentation_comp_zero X)

theorem nativeSameFOriginalCechBoundaryFromZeroCokernel_mono :
    Mono (nativeSameFOriginalCechBoundaryFromZeroCokernel X) := by
  let A := resOneAlpha X
  let d := resOneDZero X
  let p := cokernel.π A
  let q := Abelian.coimage.π d
  let m := Abelian.factorThruCoimage d
  let b := nativeSameFOriginalCechBoundaryFromZeroCokernel X
  letI : Epi p := inferInstanceAs (Epi (cokernel.π A))
  letI : Mono m := inferInstanceAs (Mono (Abelian.factorThruCoimage d))
  have hA : A ≫ d = 0 := nativeSameFFiniteStructureCechSheafAugmentation_comp_zero X
  let θ : cokernel A ⟶ Abelian.coimage d :=
    cokernel.desc A q (Abelian.comp_coimage_π_eq_zero hA)
  have hK : kernel.ι d ≫ p = 0 := by
    change kernel.ι (resOneDZero X) ≫ cokernel.π (resOneAlpha X) = 0
    rw [← nativeSameFFiniteCechSheafZeroKernelToAugmentation_comp X,
      Category.assoc, cokernel.condition, comp_zero]
  let ψ : Abelian.coimage d ⟶ cokernel A := cokernel.desc (kernel.ι d) p hK
  have hpθ : p ≫ θ = q := cokernel.π_desc _ _ _
  have hqψ : q ≫ ψ = p := cokernel.π_desc _ _ _
  have hθψ : θ ≫ ψ = 𝟙 (cokernel A) := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hpθ, hqψ, Category.comp_id]
  have hpb : p ≫ b = d := cokernel.π_desc _ _ _
  have hθm : θ ≫ m = b := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hpθ, hpb]
    exact Abelian.coimage.fac d
  have hm : Mono (θ ≫ m) := by
    constructor
    intro Z g l hg
    have h : g ≫ θ = l ≫ θ :=
      (cancel_mono m).mp (by simpa only [Category.assoc] using hg)
    simpa only [Category.assoc, hθψ, Category.comp_id] using
      congrArg (fun z : Z ⟶ Abelian.coimage d => z ≫ ψ) h
  change Mono b
  exact Eq.mp (congrArg (fun g : cokernel A ⟶
    nativeSameFFiniteStructureCechSheafCochains X 1 => Mono g) hθm) hm

variable {I₀ I₁ : X.Modules} [Injective I₀]
  (i₀ : nativeStructureModule X ⟶ I₀)
  (dI : I₀ ⟶ I₁) (hi : i₀ ≫ dI = 0)

private def resOneDesc : cokernel (resOneAlpha X) ⟶ I₁ :=
  cokernel.desc (resOneAlpha X) (nativeSameFOriginalCechToChosenResolutionZero X i₀ ≫ dI) (by
    rw [← Category.assoc, nativeSameFOriginalCechToChosenResolutionZero_comp X i₀, hi])

variable [Injective I₁]

def nativeSameFOriginalCechToChosenResolutionOne :
    nativeSameFFiniteStructureCechSheafCochains X 1 ⟶ I₁ := by
  let b := nativeSameFOriginalCechBoundaryFromZeroCokernel X
  letI : Mono b := nativeSameFOriginalCechBoundaryFromZeroCokernel_mono X
  exact Injective.factorThru (resOneDesc X i₀ dI hi) b

theorem nativeSameFOriginalCechToChosenResolutionOne_comm :
    resOneDZero X ≫ nativeSameFOriginalCechToChosenResolutionOne X i₀ dI hi =
      nativeSameFOriginalCechToChosenResolutionZero X i₀ ≫ dI := by
  let d := resOneDZero X
  let p := cokernel.π (resOneAlpha X)
  let b := nativeSameFOriginalCechBoundaryFromZeroCokernel X
  let r := resOneDesc X i₀ dI hi
  letI : Mono b := nativeSameFOriginalCechBoundaryFromZeroCokernel_mono X
  let l₁ := Injective.factorThru r b
  have hb : p ≫ b = d := cokernel.π_desc _ _ _
  have hl₁ : b ≫ l₁ = r := Injective.comp_factorThru r b
  have hpr : p ≫ r = nativeSameFOriginalCechToChosenResolutionZero X i₀ ≫ dI := cokernel.π_desc _ _ _
  change d ≫ l₁ = nativeSameFOriginalCechToChosenResolutionZero X i₀ ≫ dI
  calc
    _ = p ≫ (b ≫ l₁) := by rw [← Category.assoc, hb]
    _ = p ≫ r := congrArg (fun c => p ≫ c) hl₁
    _ = _ := hpr

theorem nativeSameFOriginalCechToChosenResolutionOne_baseComm
    {R : CommRingCat.{u}} (f : X ⟶ Spec R) :
    let F := nativeSameFActualModuleDirectImageFunctor f
    F.map (resOneDZero X) ≫ F.map (nativeSameFOriginalCechToChosenResolutionOne X i₀ dI hi) =
      F.map (nativeSameFOriginalCechToChosenResolutionZero X i₀) ≫ F.map dI := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  let d := resOneDZero X
  let l₀ := nativeSameFOriginalCechToChosenResolutionZero X i₀
  let l₁ := nativeSameFOriginalCechToChosenResolutionOne X i₀ dI hi
  change F.map d ≫ F.map l₁ = F.map l₀ ≫ F.map dI
  calc
    _ = F.map (d ≫ l₁) := (F.map_comp d l₁).symm
    _ = F.map (l₀ ≫ dI) := congrArg
      (fun c : nativeSameFFiniteStructureCechSheafCochains X 0 ⟶ I₁ => F.map c)
      (nativeSameFOriginalCechToChosenResolutionOne_comm X i₀ dI hi)
    _ = _ := F.map_comp l₀ dI

#print axioms nativeSameFOriginalCechBoundaryFromZeroCokernel_mono
#print axioms nativeSameFOriginalCechToChosenResolutionOne_comm
#print axioms nativeSameFOriginalCechToChosenResolutionOne_baseComm
end HigherReconstruction.D5ActualAffine
end
