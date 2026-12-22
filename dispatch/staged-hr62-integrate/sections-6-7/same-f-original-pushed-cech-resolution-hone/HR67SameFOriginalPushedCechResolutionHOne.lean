import HigherReconstruction.HR67SameFOriginalCechToChosenResolutionTwo
import Mathlib.Algebra.Homology.ShortComplex.Basic

/-! The degree-one map of the actual two commuting squares after the
same direct image f_*. Both cohomology objects are the cokernels of
the actual boundaries into the actual sheaf kernels, and the map is
uniquely determined there by the selected middle comparison. No
quasi-isomorphism or comparison with any derived functor is asserted. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

private abbrev originalHOneBoundary {B : Scheme.{u}} (S : ShortComplex B.Modules) :
    S.X₁ ⟶ kernel S.g :=
  kernel.lift S.g S.f S.zero

private def originalHOneCyclesMap {B : Scheme.{u}}
    (S T : ShortComplex B.Modules) (m : S.X₂ ⟶ T.X₂) (n : S.X₃ ⟶ T.X₃)
    (h : S.g ≫ n = m ≫ T.g) : kernel S.g ⟶ kernel T.g :=
  kernel.lift T.g (kernel.ι S.g ≫ m) (by
    rw [Category.assoc, ← h, ← Category.assoc, kernel.condition, zero_comp])

private theorem originalHOneCyclesMap_boundary {B : Scheme.{u}}
    (S T : ShortComplex B.Modules) (l : S.X₁ ⟶ T.X₁) (m : S.X₂ ⟶ T.X₂) (n : S.X₃ ⟶ T.X₃)
    (h₀ : S.f ≫ m = l ≫ T.f) (h₁ : S.g ≫ n = m ≫ T.g) :
    originalHOneBoundary S ≫ originalHOneCyclesMap S T m n h₁ = l ≫ originalHOneBoundary T := by
  let s := originalHOneBoundary S
  let t := originalHOneBoundary T
  let k := originalHOneCyclesMap S T m n h₁
  let i := kernel.ι S.g
  let j := kernel.ι T.g
  have hs : s ≫ i = S.f := kernel.lift_ι _ _ _
  have ht : t ≫ j = T.f := kernel.lift_ι _ _ _
  have hk : k ≫ j = i ≫ m := kernel.lift_ι _ _ _
  apply (cancel_mono j).mp
  change (s ≫ k) ≫ j = (l ≫ t) ≫ j
  calc
    _ = s ≫ (k ≫ j) := Category.assoc _ _ _
    _ = s ≫ (i ≫ m) := congrArg (fun g => s ≫ g) hk
    _ = (s ≫ i) ≫ m := (Category.assoc _ _ _).symm
    _ = S.f ≫ m := by rw [hs]
    _ = l ≫ T.f := h₀
    _ = l ≫ (t ≫ j) := by rw [ht]
    _ = _ := (Category.assoc _ _ _).symm

private def originalHOneQuotientMap {B : Scheme.{u}}
    (S T : ShortComplex B.Modules) (l : S.X₁ ⟶ T.X₁) (m : S.X₂ ⟶ T.X₂) (n : S.X₃ ⟶ T.X₃)
    (h₀ : S.f ≫ m = l ≫ T.f) (h₁ : S.g ≫ n = m ≫ T.g) :
    cokernel (originalHOneBoundary S) ⟶ cokernel (originalHOneBoundary T) :=
  cokernel.desc (originalHOneBoundary S)
    (originalHOneCyclesMap S T m n h₁ ≫ cokernel.π (originalHOneBoundary T)) (by
    rw [← Category.assoc, originalHOneCyclesMap_boundary S T l m n h₀ h₁,
      Category.assoc, cokernel.condition, comp_zero])

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [CompactSpace X]
variable (f : X ⟶ Spec R)

def nativeSameFOriginalPushedCechShort : ShortComplex (Spec R).Modules := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  refine ShortComplex.mk (F.map (nativeSameFFiniteStructureCechSheafDifferential X 0))
    (F.map (nativeSameFFiniteStructureCechSheafDifferential X 1)) ?_
  rw [← F.map_comp, nativeSameFFiniteStructureCechSheafDeltaOneDeltaZero, F.map_zero]

def nativeSameFOriginalPushedCechHOne : (Spec R).Modules :=
  cokernel (originalHOneBoundary (nativeSameFOriginalPushedCechShort f))

variable {I₀ I₁ I₂ : X.Modules}

def nativeSameFOriginalPushedResolutionShort
    (dI₀ : I₀ ⟶ I₁) (dI₁ : I₁ ⟶ I₂) (hI₁ : dI₀ ≫ dI₁ = 0) : ShortComplex (Spec R).Modules := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  refine ShortComplex.mk (F.map dI₀) (F.map dI₁) ?_
  rw [← F.map_comp, hI₁, F.map_zero]

def nativeSameFOriginalPushedResolutionHOne
    (dI₀ : I₀ ⟶ I₁) (dI₁ : I₁ ⟶ I₂) (hI₁ : dI₀ ≫ dI₁ = 0) : (Spec R).Modules :=
  cokernel (originalHOneBoundary (nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁))

variable [Injective I₀] [Injective I₁] [Injective I₂]
variable (i₀ : nativeStructureModule X ⟶ I₀)
  (dI₀ : I₀ ⟶ I₁) (hI₀ : i₀ ≫ dI₀ = 0)
  (dI₁ : I₁ ⟶ I₂) (hI₁ : dI₀ ≫ dI₁ = 0)

def nativeSameFOriginalPushedCechToResolutionCycles :
    kernel (nativeSameFOriginalPushedCechShort f).g ⟶
      kernel (nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁).g := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  exact originalHOneCyclesMap (nativeSameFOriginalPushedCechShort f)
    (nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁)
    (F.map (nativeSameFOriginalCechToChosenResolutionOne X i₀ dI₀ hI₀))
    (F.map (nativeSameFOriginalCechToChosenResolutionTwo X i₀ dI₀ hI₀ dI₁ hI₁))
    (nativeSameFOriginalCechToChosenResolutionTwo_baseComm X i₀ dI₀ hI₀ dI₁ hI₁ f)

theorem nativeSameFOriginalPushedCechToResolutionCycles_ι :
    nativeSameFOriginalPushedCechToResolutionCycles f i₀ dI₀ hI₀ dI₁ hI₁ ≫
        kernel.ι (nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁).g =
      kernel.ι (nativeSameFOriginalPushedCechShort f).g ≫
        (nativeSameFActualModuleDirectImageFunctor f).map
          (nativeSameFOriginalCechToChosenResolutionOne X i₀ dI₀ hI₀) :=
  kernel.lift_ι _ _ _

def nativeSameFOriginalPushedCechToResolutionHOne :
    nativeSameFOriginalPushedCechHOne f ⟶ nativeSameFOriginalPushedResolutionHOne f dI₀ dI₁ hI₁ := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  exact originalHOneQuotientMap (nativeSameFOriginalPushedCechShort f)
    (nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁)
    (F.map (nativeSameFOriginalCechToChosenResolutionZero X i₀))
    (F.map (nativeSameFOriginalCechToChosenResolutionOne X i₀ dI₀ hI₀))
    (F.map (nativeSameFOriginalCechToChosenResolutionTwo X i₀ dI₀ hI₀ dI₁ hI₁))
    (nativeSameFOriginalCechToChosenResolutionOne_baseComm X i₀ dI₀ hI₀ f)
    (nativeSameFOriginalCechToChosenResolutionTwo_baseComm X i₀ dI₀ hI₀ dI₁ hI₁ f)

theorem nativeSameFOriginalPushedCechToResolutionHOne_π :
    cokernel.π (originalHOneBoundary (nativeSameFOriginalPushedCechShort f)) ≫
        nativeSameFOriginalPushedCechToResolutionHOne f i₀ dI₀ hI₀ dI₁ hI₁ =
      nativeSameFOriginalPushedCechToResolutionCycles f i₀ dI₀ hI₀ dI₁ hI₁ ≫
        cokernel.π (originalHOneBoundary (nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁)) :=
  cokernel.π_desc _ _ _

theorem nativeSameFOriginalPushedCechToResolutionHOne_unique
    (q : nativeSameFOriginalPushedCechHOne f ⟶ nativeSameFOriginalPushedResolutionHOne f dI₀ dI₁ hI₁)
    (hq : cokernel.π (originalHOneBoundary (nativeSameFOriginalPushedCechShort f)) ≫ q =
      nativeSameFOriginalPushedCechToResolutionCycles f i₀ dI₀ hI₀ dI₁ hI₁ ≫
        cokernel.π (originalHOneBoundary (nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁))) :
    q = nativeSameFOriginalPushedCechToResolutionHOne f i₀ dI₀ hI₀ dI₁ hI₁ :=
  (cancel_epi (cokernel.π (originalHOneBoundary (nativeSameFOriginalPushedCechShort f)))).mp
    (hq.trans (nativeSameFOriginalPushedCechToResolutionHOne_π f i₀ dI₀ hI₀ dI₁ hI₁).symm)

#print axioms nativeSameFOriginalPushedCechToResolutionCycles_ι
#print axioms nativeSameFOriginalPushedCechToResolutionHOne_π
#print axioms nativeSameFOriginalPushedCechToResolutionHOne_unique
end HigherReconstruction.D5ActualAffine
end
