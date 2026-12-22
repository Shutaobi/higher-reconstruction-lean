import HigherReconstruction.HR67SameFOriginalCechToChosenResolutionOne
import HigherReconstruction.HR67SameFFiniteCechSheafOneKernelEpi

/-! The next comparison with the same supplied injective resolution.
Local exactness in the actual sheaf C¹ makes the actual boundary
coker δ₀ → C² mono. The extension uses d_I¹ of the supplied resolution
and its literal composition relation with d_I⁰. Neither global
section exactness nor a derived comparison is used. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

variable (X : Scheme.{u}) [CompactSpace X]

private abbrev resTwoDZero := nativeSameFFiniteStructureCechSheafDifferential X 0
private abbrev resTwoDOne := nativeSameFFiniteStructureCechSheafDifferential X 1

def nativeSameFOriginalCechBoundaryFromOneCokernel :
    cokernel (resTwoDZero X) ⟶ nativeSameFFiniteStructureCechSheafCochains X 2 :=
  cokernel.desc (resTwoDZero X) (resTwoDOne X) (nativeSameFFiniteStructureCechSheafDeltaOneDeltaZero X)

private theorem resTwoKernelToCokernel_zero :
    kernel.ι (resTwoDOne X) ≫ cokernel.π (resTwoDZero X) = 0 := by
  let e := nativeSameFFiniteCechSheafBoundaryToOneKernel X
  letI : Epi e := nativeSameFFiniteCechSheafBoundaryToOneKernel_epi X
  apply (cancel_epi e).mp
  rw [← Category.assoc, nativeSameFFiniteCechSheafBoundaryToOneKernel_ι,
    cokernel.condition, comp_zero]

theorem nativeSameFOriginalCechBoundaryFromOneCokernel_mono :
    Mono (nativeSameFOriginalCechBoundaryFromOneCokernel X) := by
  let A := resTwoDZero X
  let d := resTwoDOne X
  let p := cokernel.π A
  let q := Abelian.coimage.π d
  let m := Abelian.factorThruCoimage d
  let b := nativeSameFOriginalCechBoundaryFromOneCokernel X
  letI : Epi p := inferInstanceAs (Epi (cokernel.π A))
  letI : Mono m := inferInstanceAs (Mono (Abelian.factorThruCoimage d))
  have hA : A ≫ d = 0 := nativeSameFFiniteStructureCechSheafDeltaOneDeltaZero X
  let θ : cokernel A ⟶ Abelian.coimage d :=
    cokernel.desc A q (Abelian.comp_coimage_π_eq_zero hA)
  let ψ : Abelian.coimage d ⟶ cokernel A :=
    cokernel.desc (kernel.ι d) p (resTwoKernelToCokernel_zero X)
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
    nativeSameFFiniteStructureCechSheafCochains X 2 => Mono g) hθm) hm

variable {I₀ I₁ I₂ : X.Modules} [Injective I₀] [Injective I₁]
  (i₀ : nativeStructureModule X ⟶ I₀) (dI₀ : I₀ ⟶ I₁) (hI₀ : i₀ ≫ dI₀ = 0)
  (dI₁ : I₁ ⟶ I₂) (hI₁ : dI₀ ≫ dI₁ = 0)

private def resTwoDesc : cokernel (resTwoDZero X) ⟶ I₂ :=
  cokernel.desc (resTwoDZero X)
    (nativeSameFOriginalCechToChosenResolutionOne X i₀ dI₀ hI₀ ≫ dI₁) (by
    rw [← Category.assoc, nativeSameFOriginalCechToChosenResolutionOne_comm X i₀ dI₀ hI₀,
      Category.assoc, hI₁, comp_zero])

variable [Injective I₂]

def nativeSameFOriginalCechToChosenResolutionTwo :
    nativeSameFFiniteStructureCechSheafCochains X 2 ⟶ I₂ := by
  let b := nativeSameFOriginalCechBoundaryFromOneCokernel X
  letI : Mono b := nativeSameFOriginalCechBoundaryFromOneCokernel_mono X
  exact Injective.factorThru (resTwoDesc X i₀ dI₀ hI₀ dI₁ hI₁) b

theorem nativeSameFOriginalCechToChosenResolutionTwo_comm :
    resTwoDOne X ≫ nativeSameFOriginalCechToChosenResolutionTwo X i₀ dI₀ hI₀ dI₁ hI₁ =
      nativeSameFOriginalCechToChosenResolutionOne X i₀ dI₀ hI₀ ≫ dI₁ := by
  let d := resTwoDOne X
  let p := cokernel.π (resTwoDZero X)
  let b := nativeSameFOriginalCechBoundaryFromOneCokernel X
  let r := resTwoDesc X i₀ dI₀ hI₀ dI₁ hI₁
  letI : Mono b := nativeSameFOriginalCechBoundaryFromOneCokernel_mono X
  let l₂ := Injective.factorThru r b
  have hb : p ≫ b = d := cokernel.π_desc _ _ _
  have hl₂ : b ≫ l₂ = r := Injective.comp_factorThru r b
  have hpr : p ≫ r = nativeSameFOriginalCechToChosenResolutionOne X i₀ dI₀ hI₀ ≫ dI₁ :=
    cokernel.π_desc _ _ _
  change d ≫ l₂ = nativeSameFOriginalCechToChosenResolutionOne X i₀ dI₀ hI₀ ≫ dI₁
  calc
    _ = p ≫ (b ≫ l₂) := by rw [← Category.assoc, hb]
    _ = p ≫ r := congrArg (fun c => p ≫ c) hl₂
    _ = _ := hpr

theorem nativeSameFOriginalCechToChosenResolutionTwo_baseComm
    {R : CommRingCat.{u}} (f : X ⟶ Spec R) :
    let F := nativeSameFActualModuleDirectImageFunctor f
    F.map (resTwoDOne X) ≫ F.map (nativeSameFOriginalCechToChosenResolutionTwo X i₀ dI₀ hI₀ dI₁ hI₁) =
      F.map (nativeSameFOriginalCechToChosenResolutionOne X i₀ dI₀ hI₀) ≫ F.map dI₁ := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  let d := resTwoDOne X
  let l₁ := nativeSameFOriginalCechToChosenResolutionOne X i₀ dI₀ hI₀
  let l₂ := nativeSameFOriginalCechToChosenResolutionTwo X i₀ dI₀ hI₀ dI₁ hI₁
  change F.map d ≫ F.map l₂ = F.map l₁ ≫ F.map dI₁
  calc
    _ = F.map (d ≫ l₂) := (F.map_comp d l₂).symm
    _ = F.map (l₁ ≫ dI₁) := congrArg
      (fun c : nativeSameFFiniteStructureCechSheafCochains X 1 ⟶ I₂ => F.map c)
      (nativeSameFOriginalCechToChosenResolutionTwo_comm X i₀ dI₀ hI₀ dI₁ hI₁)
    _ = _ := F.map_comp l₁ dI₁

#print axioms nativeSameFOriginalCechBoundaryFromOneCokernel_mono
#print axioms nativeSameFOriginalCechToChosenResolutionTwo_comm
#print axioms nativeSameFOriginalCechToChosenResolutionTwo_baseComm
end HigherReconstruction.D5ActualAffine
end
