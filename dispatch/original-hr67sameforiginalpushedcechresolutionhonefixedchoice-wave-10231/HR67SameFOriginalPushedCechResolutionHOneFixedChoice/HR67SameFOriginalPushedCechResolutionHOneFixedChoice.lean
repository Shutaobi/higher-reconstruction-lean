import HigherReconstruction.HR67SameFOriginalPushedCechResolutionHOne

/-! For the fixed supplied resolution the degree-one quotient map
does not depend on which compatible comparison is used. The actual
first two Čech boundary monomorphisms provide a homotopy through
degree one; after the same additive f_* the two terms are killed by
the actual target boundary and the actual source kernel. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u v w

private theorem originalHOneFixedChoice_targetBoundary
    {D : Type v} [Category.{w} D] [Abelian D] (S T : ShortComplex D)
    (m m' : S.X₂ ⟶ T.X₂) (s₁ : S.X₂ ⟶ T.X₁) (s₂ : S.X₃ ⟶ T.X₂)
    (h : m' - m = (s₁ ≫ T.f) + (S.g ≫ s₂))
    (k k' : kernel S.g ⟶ kernel T.g)
    (hk : k ≫ kernel.ι T.g = kernel.ι S.g ≫ m)
    (hk' : k' ≫ kernel.ι T.g = kernel.ι S.g ≫ m') :
    let b := kernel.lift T.g T.f T.zero
    k' ≫ cokernel.π b = k ≫ cokernel.π b := by
  let i := kernel.ι S.g
  let j := kernel.ι T.g
  let b : T.X₁ ⟶ kernel T.g := kernel.lift T.g T.f T.zero
  let p : kernel T.g ⟶ cokernel b := cokernel.π b
  let z : kernel S.g ⟶ T.X₁ := i ≫ s₁
  change k' ≫ p = k ≫ p
  have hz : i ≫ (S.g ≫ s₂) = 0 := by
    rw [← Category.assoc, kernel.condition, zero_comp]
  have hw : i ≫ (m' - m) = z ≫ T.f := by
    rw [h, Preadditive.comp_add, hz, add_zero, ← Category.assoc]
  have hbj : b ≫ j = T.f := kernel.lift_ι _ _ _
  have hdiff : k' - k = z ≫ b := by
    apply (cancel_mono j).mp
    calc
      _ = (k' ≫ j) - (k ≫ j) := by rw [Preadditive.sub_comp]
      _ = (i ≫ m') - (i ≫ m) := congrArg₂
        (fun a c : kernel S.g ⟶ T.X₂ => a - c) hk' hk
      _ = i ≫ (m' - m) := by rw [Preadditive.comp_sub]
      _ = z ≫ T.f := hw
      _ = z ≫ (b ≫ j) := congrArg (fun g : T.X₁ ⟶ T.X₂ => z ≫ g) hbj.symm
      _ = _ := (Category.assoc z b j).symm
  have hbp : b ≫ p = 0 := cokernel.condition b
  have hkill : (k' - k) ≫ p = 0 := calc
    _ = (z ≫ b) ≫ p := congrArg (fun g : kernel S.g ⟶ kernel T.g => g ≫ p) hdiff
    _ = z ≫ (b ≫ p) := Category.assoc z b p
    _ = z ≫ 0 := congrArg (fun g : T.X₁ ⟶ cokernel b => z ≫ g) hbp
    _ = 0 := by simp only [comp_zero]
  exact sub_eq_zero.mp (by simpa only [Preadditive.sub_comp] using hkill)

variable (X : Scheme.{u}) [CompactSpace X]
variable {I₀ I₁ : X.Modules} [Injective I₀] [Injective I₁]
variable (i₀ : nativeStructureModule X ⟶ I₀)
  (dI₀ : I₀ ⟶ I₁) (hI₀ : i₀ ≫ dI₀ = 0)

theorem nativeSameFOriginalCechChosenResolution_homotopyOne
    (l₀' : nativeSameFFiniteStructureCechSheafCochains X 0 ⟶ I₀)
    (l₁' : nativeSameFFiniteStructureCechSheafCochains X 1 ⟶ I₁)
    (hA' : nativeSameFFiniteStructureCechSheafAugmentation X ≫ l₀' = i₀)
    (hD' : nativeSameFFiniteStructureCechSheafDifferential X 0 ≫ l₁' = l₀' ≫ dI₀) :
    ∃ (s₁ : nativeSameFFiniteStructureCechSheafCochains X 1 ⟶ I₀)
      (s₂ : nativeSameFFiniteStructureCechSheafCochains X 2 ⟶ I₁),
      l₀' - nativeSameFOriginalCechToChosenResolutionZero X i₀ =
          nativeSameFFiniteStructureCechSheafDifferential X 0 ≫ s₁ ∧
      l₁' - nativeSameFOriginalCechToChosenResolutionOne X i₀ dI₀ hI₀ =
          (s₁ ≫ dI₀) + (nativeSameFFiniteStructureCechSheafDifferential X 1 ≫ s₂) := by
  let A := nativeSameFFiniteStructureCechSheafAugmentation X
  let d₀ := nativeSameFFiniteStructureCechSheafDifferential X 0
  let d₁ := nativeSameFFiniteStructureCechSheafDifferential X 1
  let l₀ := nativeSameFOriginalCechToChosenResolutionZero X i₀
  let l₁ := nativeSameFOriginalCechToChosenResolutionOne X i₀ dI₀ hI₀
  let v₀ := l₀' - l₀
  have hA : A ≫ l₀ = i₀ := nativeSameFOriginalCechToChosenResolutionZero_comp X i₀
  have hD : d₀ ≫ l₁ = l₀ ≫ dI₀ := nativeSameFOriginalCechToChosenResolutionOne_comm X i₀ dI₀ hI₀
  have hv₀ : A ≫ v₀ = 0 := by
    change A ≫ (l₀' - l₀) = 0
    rw [Preadditive.comp_sub, hA', hA, sub_self]
  let p₀ := cokernel.π A
  let b₀ := nativeSameFOriginalCechBoundaryFromZeroCokernel X
  let r₀ := cokernel.desc A v₀ hv₀
  letI : Mono b₀ := nativeSameFOriginalCechBoundaryFromZeroCokernel_mono X
  let s₁ := Injective.factorThru r₀ b₀
  have hb₀ : p₀ ≫ b₀ = d₀ := cokernel.π_desc _ _ _
  have hs₁ : b₀ ≫ s₁ = r₀ := Injective.comp_factorThru r₀ b₀
  have hr₀ : p₀ ≫ r₀ = v₀ := cokernel.π_desc _ _ _
  have e₀ : d₀ ≫ s₁ = v₀ := by
    rw [← hb₀, Category.assoc, hs₁, hr₀]
  have hd : d₀ ≫ (l₁' - l₁) = v₀ ≫ dI₀ := by
    change d₀ ≫ (l₁' - l₁) = (l₀' - l₀) ≫ dI₀
    rw [Preadditive.comp_sub, Preadditive.sub_comp, hD', hD]
  let v₁ := (l₁' - l₁) - (s₁ ≫ dI₀)
  have hv₁ : d₀ ≫ v₁ = 0 := by
    change d₀ ≫ ((l₁' - l₁) - (s₁ ≫ dI₀)) = 0
    rw [Preadditive.comp_sub, hd, ← Category.assoc, e₀, sub_self]
  let p₁ := cokernel.π d₀
  let b₁ := nativeSameFOriginalCechBoundaryFromOneCokernel X
  let r₁ := cokernel.desc d₀ v₁ hv₁
  letI : Mono b₁ := nativeSameFOriginalCechBoundaryFromOneCokernel_mono X
  let s₂ := Injective.factorThru r₁ b₁
  have hb₁ : p₁ ≫ b₁ = d₁ := cokernel.π_desc _ _ _
  have hs₂ : b₁ ≫ s₂ = r₁ := Injective.comp_factorThru r₁ b₁
  have hr₁ : p₁ ≫ r₁ = v₁ := cokernel.π_desc _ _ _
  have e₁ : d₁ ≫ s₂ = v₁ := by
    rw [← hb₁, Category.assoc, hs₂, hr₁]
  refine ⟨s₁, s₂, e₀.symm, ?_⟩
  have hv : (l₁' - l₁) - (s₁ ≫ dI₀) = d₁ ≫ s₂ := e₁.symm
  exact (sub_eq_iff_eq_add.mp hv).trans (add_comm _ _)

variable {I₂ : X.Modules} [Injective I₂] {R : CommRingCat.{u}}
variable (f : X ⟶ Spec R) (dI₁ : I₁ ⟶ I₂) (hI₁ : dI₀ ≫ dI₁ = 0)

theorem nativeSameFOriginalPushedCechToResolutionHOne_fixedResolution_unique
    (l₀' : nativeSameFFiniteStructureCechSheafCochains X 0 ⟶ I₀)
    (l₁' : nativeSameFFiniteStructureCechSheafCochains X 1 ⟶ I₁)
    (hA' : nativeSameFFiniteStructureCechSheafAugmentation X ≫ l₀' = i₀)
    (hD' : nativeSameFFiniteStructureCechSheafDifferential X 0 ≫ l₁' = l₀' ≫ dI₀)
    (k' : kernel (nativeSameFOriginalPushedCechShort f).g ⟶
      kernel (nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁).g)
    (hk' : k' ≫ kernel.ι (nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁).g =
      kernel.ι (nativeSameFOriginalPushedCechShort f).g ≫
        (nativeSameFActualModuleDirectImageFunctor f).map l₁')
    (q' : nativeSameFOriginalPushedCechHOne f ⟶ nativeSameFOriginalPushedResolutionHOne f dI₀ dI₁ hI₁)
    (hq' :
      let S := nativeSameFOriginalPushedCechShort f
      let T := nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁
      cokernel.π (kernel.lift S.g S.f S.zero) ≫ q' =
        k' ≫ cokernel.π (kernel.lift T.g T.f T.zero)) :
    q' = nativeSameFOriginalPushedCechToResolutionHOne f i₀ dI₀ hI₀ dI₁ hI₁ := by
  obtain ⟨s₁, s₂, _, hs⟩ :=
    nativeSameFOriginalCechChosenResolution_homotopyOne X i₀ dI₀ hI₀ l₀' l₁' hA' hD'
  let S := nativeSameFOriginalPushedCechShort f
  let T := nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁
  let F := nativeSameFActualModuleDirectImageFunctor f
  let l₁ := nativeSameFOriginalCechToChosenResolutionOne X i₀ dI₀ hI₀
  let b : T.X₁ ⟶ kernel T.g := kernel.lift T.g T.f T.zero
  let p : kernel T.g ⟶ cokernel b := cokernel.π b
  let k : kernel S.g ⟶ kernel T.g :=
    nativeSameFOriginalPushedCechToResolutionCycles f i₀ dI₀ hI₀ dI₁ hI₁
  let lF : S.X₂ ⟶ T.X₂ := F.map l₁
  let lF' : S.X₂ ⟶ T.X₂ := F.map l₁'
  let sF₁ : S.X₂ ⟶ T.X₁ := F.map s₁
  let sF₂ : S.X₃ ⟶ T.X₂ := F.map s₂
  have hF : lF' - lF = (sF₁ ≫ T.f) + (S.g ≫ sF₂) := by
    change F.map l₁' - F.map l₁ = (F.map s₁ ≫ F.map dI₀) +
      (F.map (nativeSameFFiniteStructureCechSheafDifferential X 1) ≫ F.map s₂)
    simpa only [F.map_sub, F.map_add, F.map_comp] using
      congrArg (fun g : nativeSameFFiniteStructureCechSheafCochains X 1 ⟶ I₁ => F.map g) hs
  have hk : k ≫ kernel.ι T.g = kernel.ι S.g ≫ lF :=
    nativeSameFOriginalPushedCechToResolutionCycles_ι f i₀ dI₀ hI₀ dI₁ hI₁
  have hk'' : k' ≫ kernel.ι T.g = kernel.ι S.g ≫ lF' := hk'
  have he : k' ≫ p = k ≫ p :=
    originalHOneFixedChoice_targetBoundary S T lF lF' sF₁ sF₂ hF k k' hk hk''
  let ps := cokernel.π (kernel.lift S.g S.f S.zero)
  have hq'₀ : ps ≫ q' = k' ≫ p := hq'
  have hq'₁ : ps ≫ q' = k ≫ p := hq'₀.trans he
  exact nativeSameFOriginalPushedCechToResolutionHOne_unique f i₀ dI₀ hI₀ dI₁ hI₁ q' hq'₁

#print axioms nativeSameFOriginalCechChosenResolution_homotopyOne
#print axioms nativeSameFOriginalPushedCechToResolutionHOne_fixedResolution_unique
end HigherReconstruction.D5ActualAffine
end
