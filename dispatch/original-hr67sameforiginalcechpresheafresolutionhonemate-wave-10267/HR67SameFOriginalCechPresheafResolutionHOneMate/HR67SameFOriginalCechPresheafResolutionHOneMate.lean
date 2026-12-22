import HigherReconstruction.HR67SameFOriginalPushedCechHOneSheafify
import HigherReconstruction.HR67SameFOriginalCechPresheafToPushedResolutionHOne

/-! Take the identity-scalar sheafification mate of the actual presheaf
class map into H¹ of the supplied pushed resolution. Its literal
Čech class formula forces agreement with the existing comparison
through the ordinary sheafification cokernel, without any use of Rf_*. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

attribute [local instance] Types.instFunLike Types.instConcreteCategory

private abbrev originalMateForget (R : CommRingCat.{u}) :
    (Spec R).Modules ⥤ PresheafOfModules.{u} (Spec R).ringCatSheaf.val :=
  SheafOfModules.forget.{u} (Spec R).ringCatSheaf

private abbrev originalMateSheafify (R : CommRingCat.{u}) :
    PresheafOfModules.{u} (Spec R).ringCatSheaf.val ⥤ (Spec R).Modules :=
  PresheafOfModules.sheafification (R := (Spec R).ringCatSheaf)
    (𝟙 (Spec R).ringCatSheaf.val)

private def originalMateAdjunction (R : CommRingCat.{u}) :
    originalMateSheafify R ⊣ originalMateForget R :=
  PresheafOfModules.sheafificationAdjunction (R := (Spec R).ringCatSheaf)
    (𝟙 (Spec R).ringCatSheaf.val)

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

private theorem originalMate_cancelClass (f : X ⟶ Spec R) {M : (Spec R).Modules}
    (a b : nativeSameFFiniteCechBaseCechHOneSheaf f ⟶ M)
    (h : (originalMateSheafify R).map (nativeSameFFiniteCechBaseCechHOneClass f) ≫ a =
      (originalMateSheafify R).map (nativeSameFFiniteCechBaseCechHOneClass f) ≫ b) :
    a = b := by
  let L := originalMateSheafify R
  let c := nativeSameFFiniteCechBaseBoundaryToCycles f
  let p := nativeSameFFiniteCechBaseCechHOneClass f
  let e := PreservesCokernel.iso L c
  let r := cokernel.π (L.map c)
  have hπ : L.map p ≫ e.hom = r := PreservesCokernel.π_iso_hom L c
  have he : r ≫ e.inv = L.map p := calc
    _ = (L.map p ≫ e.hom) ≫ e.inv := congrArg (fun z => z ≫ e.inv) hπ.symm
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hh : r ≫ (e.inv ≫ a) = r ≫ (e.inv ≫ b) := by
    rw [← Category.assoc, ← Category.assoc, he]
    exact h
  exact (cancel_epi e.inv).mp ((cancel_epi r).mp hh)

variable (f : X ⟶ Spec R)
variable {I₀ I₁ I₂ : X.Modules} [Injective I₀] [Injective I₁] [Injective I₂]
variable (i₀ : nativeStructureModule X ⟶ I₀)
  (dI₀ : I₀ ⟶ I₁) (hI₀ : i₀ ≫ dI₀ = 0)
  (dI₁ : I₁ ⟶ I₂) (hI₁ : dI₀ ≫ dI₁ = 0)

def nativeSameFOriginalCechPresheafToPushedResolutionHOne_mate :
    nativeSameFFiniteCechBaseCechHOneSheaf f ⟶ nativeSameFOriginalPushedResolutionHOne f dI₀ dI₁ hI₁ :=
  ((originalMateAdjunction R).homEquiv (nativeSameFFiniteCechBaseCechHOnePresheaf f)
    (nativeSameFOriginalPushedResolutionHOne f dI₀ dI₁ hI₁)).symm
    (nativeSameFOriginalCechPresheafToPushedResolutionHOne f i₀ dI₀ hI₀ dI₁ hI₁)

theorem nativeSameFOriginalCechPresheafToPushedResolutionHOne_mate_counit :
    nativeSameFOriginalCechPresheafToPushedResolutionHOne_mate f i₀ dI₀ hI₀ dI₁ hI₁ =
      (originalMateSheafify R).map
        (nativeSameFOriginalCechPresheafToPushedResolutionHOne f i₀ dI₀ hI₀ dI₁ hI₁) ≫
      (originalMateAdjunction R).counit.app
        (nativeSameFOriginalPushedResolutionHOne f dI₀ dI₁ hI₁) := by
  unfold nativeSameFOriginalCechPresheafToPushedResolutionHOne_mate
  rw [Adjunction.homEquiv_counit]

theorem nativeSameFOriginalCechPresheafToPushedResolutionHOne_mate_eq :
    nativeSameFOriginalCechPresheafToPushedResolutionHOne_mate f i₀ dI₀ hI₀ dI₁ hI₁ =
      (nativeSameFOriginalPushedCechHOneSheafifyIso f).hom ≫
        nativeSameFOriginalPushedCechToResolutionHOne f i₀ dI₀ hI₀ dI₁ hI₁ := by
  let L := originalMateSheafify R
  let U := originalMateForget R
  let J := originalMateAdjunction R
  let S := nativeSameFOriginalPushedCechShort f
  let T := nativeSameFOriginalPushedResolutionShort f dI₀ dI₁ hI₁
  let H := nativeSameFOriginalPushedResolutionHOne f dI₀ dI₁ hI₁
  let p := nativeSameFFiniteCechBaseCechHOneClass f
  let m := nativeSameFOriginalCechPresheafToPushedResolutionHOne f i₀ dI₀ hI₀ dI₁ hI₁
  let mate := nativeSameFOriginalCechPresheafToPushedResolutionHOne_mate f i₀ dI₀ hI₀ dI₁ hI₁
  let K := kernel S.g
  let e := nativeSameFOriginalPushedCechCyclesForgetIso f
  let eK := nativeSameFOriginalPushedCechCyclesSheafifyIso f
  let eH := nativeSameFOriginalPushedCechHOneSheafifyIso f
  let pS := cokernel.π (kernel.lift S.g S.f S.zero)
  let pT := cokernel.π (kernel.lift T.g T.f T.zero)
  let k := nativeSameFOriginalPushedCechToResolutionCycles f i₀ dI₀ hI₀ dI₁ hI₁
  let q := nativeSameFOriginalPushedCechToResolutionHOne f i₀ dI₀ hI₀ dI₁ hI₁
  have hm : mate = L.map m ≫ J.counit.app H :=
    nativeSameFOriginalCechPresheafToPushedResolutionHOne_mate_counit f i₀ dI₀ hI₀ dI₁ hI₁
  have hp : p ≫ m = e.inv ≫ U.map (k ≫ pT) :=
    nativeSameFOriginalCechPresheafToPushedResolutionHOne_class f i₀ dI₀ hI₀ dI₁ hI₁
  have hε : L.map (U.map (k ≫ pT)) ≫ J.counit.app H = J.counit.app K ≫ (k ≫ pT) :=
    J.counit.naturality (k ≫ pT)
  have heK : eK.hom = L.map e.inv ≫ J.counit.app K := rfl
  have hleft : L.map p ≫ mate = eK.hom ≫ (k ≫ pT) := calc
    _ = L.map p ≫ (L.map m ≫ J.counit.app H) := congrArg (fun g => L.map p ≫ g) hm
    _ = (L.map p ≫ L.map m) ≫ J.counit.app H := (Category.assoc _ _ _).symm
    _ = L.map (p ≫ m) ≫ J.counit.app H :=
      congrArg (fun g => g ≫ J.counit.app H) (L.map_comp p m).symm
    _ = L.map (e.inv ≫ U.map (k ≫ pT)) ≫ J.counit.app H := by rw [hp]
    _ = (L.map e.inv ≫ L.map (U.map (k ≫ pT))) ≫ J.counit.app H :=
      congrArg (fun g => g ≫ J.counit.app H) (L.map_comp e.inv (U.map (k ≫ pT)))
    _ = L.map e.inv ≫ (L.map (U.map (k ≫ pT)) ≫ J.counit.app H) := Category.assoc _ _ _
    _ = L.map e.inv ≫ (J.counit.app K ≫ (k ≫ pT)) :=
      congrArg (fun g => L.map e.inv ≫ g) hε
    _ = (L.map e.inv ≫ J.counit.app K) ≫ (k ≫ pT) := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun g => g ≫ (k ≫ pT)) heK.symm
  have hC : L.map p ≫ eH.hom = eK.hom ≫ pS :=
    nativeSameFOriginalPushedCechHOneSheafifyIso_class f
  have hT : pS ≫ q = k ≫ pT :=
    nativeSameFOriginalPushedCechToResolutionHOne_π f i₀ dI₀ hI₀ dI₁ hI₁
  have hright : L.map p ≫ (eH.hom ≫ q) = eK.hom ≫ (k ≫ pT) := calc
    _ = (L.map p ≫ eH.hom) ≫ q := (Category.assoc _ _ _).symm
    _ = (eK.hom ≫ pS) ≫ q := congrArg (fun g => g ≫ q) hC
    _ = eK.hom ≫ (pS ≫ q) := Category.assoc _ _ _
    _ = _ := congrArg (fun g => eK.hom ≫ g) hT
  exact originalMate_cancelClass f mate (eH.hom ≫ q) (hleft.trans hright.symm)

#print axioms nativeSameFOriginalCechPresheafToPushedResolutionHOne_mate_counit
#print axioms nativeSameFOriginalCechPresheafToPushedResolutionHOne_mate_eq
end HigherReconstruction.D5ActualAffine
end
