import HigherReconstruction.HR67SameFOriginalPushedCechCyclesForget

/-! The actual base Čech presheaf classes map to the underlying presheaf
of H¹ of the same supplied pushed resolution. The given boundary
is killed by the literal pushed comparison and the resolution
cokernel. This constructs the presheaf class map before invoking
sheafification; it does not assert a derived comparison. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

private abbrev originalPresheafResolutionForget (R : CommRingCat.{u}) :
    (Spec R).Modules ⥤ PresheafOfModules.{u} (Spec R).ringCatSheaf.val :=
  SheafOfModules.forget.{u} (Spec R).ringCatSheaf

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}
variable (f : X ⟶ Spec R)
variable {I₀ I₁ I₂ : X.Modules} [Injective I₀] [Injective I₁] [Injective I₂]
variable (i₀ : nativeStructureModule X ⟶ I₀)
  (dI₀ : I₀ ⟶ I₁) (hI₀ : i₀ ≫ dI₀ = 0)
  (dI₁ : I₁ ⟶ I₂) (hI₁ : dI₀ ≫ dI₁ = 0)

def nativeSameFOriginalCechPresheafResolutionCycleClass :
    nativeSameFFiniteCechBaseCocyclePresheaf f ⟶
      (originalPresheafResolutionForget R).obj
        (nativeSameFOriginalPushedResolutionHOne f dI₀ dI₁ hI₁) :=
  let T := nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁
  let p := cokernel.π (kernel.lift T.g T.f T.zero)
  (nativeSameFOriginalPushedCechCyclesForgetIso f).inv ≫
    (originalPresheafResolutionForget R).map
      (nativeSameFOriginalPushedCechToResolutionCycles f i₀ dI₀ hI₀ dI₁ hI₁ ≫ p)

theorem nativeSameFOriginalCechPresheafResolutionCycleClass_killsBoundary :
    nativeSameFFiniteCechBaseBoundaryToCycles f ≫
      nativeSameFOriginalCechPresheafResolutionCycleClass f i₀ dI₀ hI₀ dI₁ hI₁ = 0 := by
  let U := originalPresheafResolutionForget R
  let S := nativeSameFOriginalPushedCechShort f
  let T := nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁
  let b := kernel.lift S.g S.f S.zero
  let c := nativeSameFFiniteCechBaseBoundaryToCycles f
  let e := nativeSameFOriginalPushedCechCyclesForgetIso f
  let pS := cokernel.π b
  let p := cokernel.π (kernel.lift T.g T.f T.zero)
  let k : kernel S.g ⟶ kernel T.g :=
    nativeSameFOriginalPushedCechToResolutionCycles f i₀ dI₀ hI₀ dI₁ hI₁
  let H := nativeSameFOriginalPushedResolutionHOne f dI₀ dI₁ hI₁
  let q : cokernel b ⟶ H := nativeSameFOriginalPushedCechToResolutionHOne f i₀ dI₀ hI₀ dI₁ hI₁
  change c ≫ (e.inv ≫ U.map (k ≫ p)) = 0
  have hb : U.map b ≫ e.hom = c := nativeSameFOriginalPushedCechCyclesForgetIso_boundary f
  have hc : c ≫ e.inv = U.map b := calc
    _ = (U.map b ≫ e.hom) ≫ e.inv :=
      congrArg (fun h : U.obj S.X₁ ⟶ nativeSameFFiniteCechBaseCocyclePresheaf f => h ≫ e.inv)
        hb.symm
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hπ : pS ≫ q = k ≫ p :=
    nativeSameFOriginalPushedCechToResolutionHOne_π f i₀ dI₀ hI₀ dI₁ hI₁
  have hkill : b ≫ (k ≫ p) = 0 := calc
    _ = b ≫ (pS ≫ q) := congrArg (fun h : kernel S.g ⟶ H => b ≫ h) hπ.symm
    _ = (b ≫ pS) ≫ q := (Category.assoc _ _ _).symm
    _ = _ := by rw [cokernel.condition, zero_comp]
  calc
    _ = (c ≫ e.inv) ≫ U.map (k ≫ p) := (Category.assoc _ _ _).symm
    _ = U.map b ≫ U.map (k ≫ p) := congrArg (fun h => h ≫ U.map (k ≫ p)) hc
    _ = U.map (b ≫ (k ≫ p)) := (U.map_comp b (k ≫ p)).symm
    _ = U.map (0 : S.X₁ ⟶ H) := congrArg (fun h : S.X₁ ⟶ H => U.map h) hkill
    _ = 0 := by simp only [U.map_zero]

def nativeSameFOriginalCechPresheafToPushedResolutionHOne :
    nativeSameFFiniteCechBaseCechHOnePresheaf f ⟶
      (originalPresheafResolutionForget R).obj
        (nativeSameFOriginalPushedResolutionHOne f dI₀ dI₁ hI₁) :=
  cokernel.desc (nativeSameFFiniteCechBaseBoundaryToCycles f)
    (nativeSameFOriginalCechPresheafResolutionCycleClass f i₀ dI₀ hI₀ dI₁ hI₁)
    (nativeSameFOriginalCechPresheafResolutionCycleClass_killsBoundary f i₀ dI₀ hI₀ dI₁ hI₁)

theorem nativeSameFOriginalCechPresheafToPushedResolutionHOne_class :
    nativeSameFFiniteCechBaseCechHOneClass f ≫
        nativeSameFOriginalCechPresheafToPushedResolutionHOne f i₀ dI₀ hI₀ dI₁ hI₁ =
      nativeSameFOriginalCechPresheafResolutionCycleClass f i₀ dI₀ hI₀ dI₁ hI₁ :=
  cokernel.π_desc _ _ _

#print axioms nativeSameFOriginalCechPresheafResolutionCycleClass_killsBoundary
#print axioms nativeSameFOriginalCechPresheafToPushedResolutionHOne_class
end HigherReconstruction.D5ActualAffine
end
