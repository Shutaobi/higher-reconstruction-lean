import HigherReconstruction.HR67SameFOriginalPushedCechCyclesForget
import HigherReconstruction.HR67SameFFiniteCechBaseHOneSheafification
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! The sheafification of the actual presheaf Čech H¹ cokernel is the
ordinary H¹ cokernel of the actual pushed Čech sheaf complex. The
identity-scalar counit and the original boundary identify the two
class maps. No derived direct image or acyclicity is asserted. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u v w

private def originalCechCokernelSquareIso
    {D : Type v} [Category.{w} D] [Abelian D] {A B A' B' : D}
    (b : A ⟶ B) (c : A' ⟶ B') (p : A ≅ A') (q : B ≅ B')
    (h : b ≫ q.hom = p.hom ≫ c) : cokernel b ≅ cokernel c := by
  have hInv : c ≫ q.inv = p.inv ≫ b := calc
    _ = (p.inv ≫ p.hom) ≫ (c ≫ q.inv) := by rw [p.inv_hom_id, Category.id_comp]
    _ = p.inv ≫ ((p.hom ≫ c) ≫ q.inv) := by simp only [Category.assoc]
    _ = p.inv ≫ ((b ≫ q.hom) ≫ q.inv) :=
      congrArg (fun g : A ⟶ B' => p.inv ≫ (g ≫ q.inv)) h.symm
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let g := cokernel.desc b (q.hom ≫ cokernel.π c) (by
    rw [← Category.assoc, h, Category.assoc, cokernel.condition, comp_zero])
  let z := cokernel.desc c (q.inv ≫ cokernel.π b) (by
    rw [← Category.assoc, hInv, Category.assoc, cokernel.condition, comp_zero])
  have hg : cokernel.π b ≫ g = q.hom ≫ cokernel.π c := cokernel.π_desc _ _ _
  have hz : cokernel.π c ≫ z = q.inv ≫ cokernel.π b := cokernel.π_desc _ _ _
  refine ⟨g, z, ?_, ?_⟩
  · apply (cancel_epi (cokernel.π b)).mp
    rw [← Category.assoc, hg, Category.assoc, hz, Iso.hom_inv_id_assoc, Category.comp_id]
  · apply (cancel_epi (cokernel.π c)).mp
    rw [← Category.assoc, hz, Category.assoc, hg, Iso.inv_hom_id_assoc, Category.comp_id]

private theorem originalCechCokernelSquareIso_π
    {D : Type v} [Category.{w} D] [Abelian D] {A B A' B' : D}
    (b : A ⟶ B) (c : A' ⟶ B') (p : A ≅ A') (q : B ≅ B')
    (h : b ≫ q.hom = p.hom ≫ c) :
    cokernel.π b ≫ (originalCechCokernelSquareIso b c p q h).hom =
      q.hom ≫ cokernel.π c :=
  cokernel.π_desc _ _ _

attribute [local instance] Types.instFunLike Types.instConcreteCategory

private abbrev pushedCechBaseForget (R : CommRingCat.{u}) :
    (Spec R).Modules ⥤ PresheafOfModules.{u} (Spec R).ringCatSheaf.val :=
  SheafOfModules.forget.{u} (Spec R).ringCatSheaf

private abbrev pushedCechBaseSheafify (R : CommRingCat.{u}) :
    PresheafOfModules.{u} (Spec R).ringCatSheaf.val ⥤ (Spec R).Modules :=
  PresheafOfModules.sheafification (R := (Spec R).ringCatSheaf)
    (𝟙 (Spec R).ringCatSheaf.val)

private def pushedCechBaseSheafifyCounit (R : CommRingCat.{u}) :
    pushedCechBaseForget R ⋙ pushedCechBaseSheafify R ≅ 𝟭 (Spec R).Modules := by
  let B := (Spec R).ringCatSheaf
  let U := pushedCechBaseForget R
  let L := pushedCechBaseSheafify R
  let adj : L ⊣ U :=
    PresheafOfModules.sheafificationAdjunction (R := B) (𝟙 B.val)
  let ff : U.FullyFaithful := SheafOfModules.fullyFaithfulForget.{u} B
  letI : U.Full := ff.full
  letI : U.Faithful := ff.faithful
  letI : IsIso adj.counit := by infer_instance
  exact asIso adj.counit

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

private abbrev pushedCechSheafBoundary (f : X ⟶ Spec R) :=
  let S := nativeSameFOriginalPushedCechShort f
  kernel.lift S.g S.f S.zero

def nativeSameFOriginalPushedCechCyclesSheafifyIso (f : X ⟶ Spec R) :
    (pushedCechBaseSheafify R).obj (nativeSameFFiniteCechBaseCocyclePresheaf f) ≅
      kernel (nativeSameFOriginalPushedCechShort f).g :=
  let K := kernel (nativeSameFOriginalPushedCechShort f).g
  (pushedCechBaseSheafify R).mapIso (nativeSameFOriginalPushedCechCyclesForgetIso f).symm ≪≫
    (pushedCechBaseSheafifyCounit R).app K

private theorem pushedCechBaseSheafify_boundary (f : X ⟶ Spec R) :
    let S := nativeSameFOriginalPushedCechShort f
    (pushedCechBaseSheafify R).map (nativeSameFFiniteCechBaseBoundaryToCycles f) ≫
        (nativeSameFOriginalPushedCechCyclesSheafifyIso f).hom =
      ((pushedCechBaseSheafifyCounit R).app S.X₁).hom ≫ pushedCechSheafBoundary f := by
  let S := nativeSameFOriginalPushedCechShort f
  let U := pushedCechBaseForget R
  let L := pushedCechBaseSheafify R
  let K := kernel S.g
  let ε := pushedCechBaseSheafifyCounit R
  let e := nativeSameFOriginalPushedCechCyclesForgetIso f
  let b := pushedCechSheafBoundary f
  let c := nativeSameFFiniteCechBaseBoundaryToCycles f
  change L.map c ≫ (L.map e.inv ≫ (ε.app K).hom) = (ε.app S.X₁).hom ≫ b
  have h : U.map b ≫ e.hom = c := nativeSameFOriginalPushedCechCyclesForgetIso_boundary f
  have hInv : c ≫ e.inv = U.map b := calc
    _ = (U.map b ≫ e.hom) ≫ e.inv :=
      congrArg (fun g : U.obj S.X₁ ⟶ nativeSameFFiniteCechBaseCocyclePresheaf f => g ≫ e.inv)
        h.symm
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hNat : L.map (U.map b) ≫ (ε.app K).hom = (ε.app S.X₁).hom ≫ b :=
    ε.hom.naturality b
  calc
    _ = (L.map c ≫ L.map e.inv) ≫ (ε.app K).hom := (Category.assoc _ _ _).symm
    _ = L.map (c ≫ e.inv) ≫ (ε.app K).hom :=
      congrArg (fun g => g ≫ (ε.app K).hom) (L.map_comp c e.inv).symm
    _ = L.map (U.map b) ≫ (ε.app K).hom := by rw [hInv]
    _ = _ := hNat

def nativeSameFOriginalPushedCechHOneSheafifyIso (f : X ⟶ Spec R) :
    nativeSameFFiniteCechBaseCechHOneSheaf f ≅ nativeSameFOriginalPushedCechHOne f := by
  let L := pushedCechBaseSheafify R
  let S := nativeSameFOriginalPushedCechShort f
  let c := nativeSameFFiniteCechBaseBoundaryToCycles f
  let b := pushedCechSheafBoundary f
  change L.obj (cokernel c) ≅ cokernel b
  exact PreservesCokernel.iso L c ≪≫ originalCechCokernelSquareIso (L.map c) b
    ((pushedCechBaseSheafifyCounit R).app S.X₁) (nativeSameFOriginalPushedCechCyclesSheafifyIso f)
    (pushedCechBaseSheafify_boundary f)

theorem nativeSameFOriginalPushedCechHOneSheafifyIso_class (f : X ⟶ Spec R) :
    (pushedCechBaseSheafify R).map (nativeSameFFiniteCechBaseCechHOneClass f) ≫
        (nativeSameFOriginalPushedCechHOneSheafifyIso f).hom =
      (nativeSameFOriginalPushedCechCyclesSheafifyIso f).hom ≫
        cokernel.π (pushedCechSheafBoundary f) := by
  let L := pushedCechBaseSheafify R
  let S := nativeSameFOriginalPushedCechShort f
  let c := nativeSameFFiniteCechBaseBoundaryToCycles f
  let b := pushedCechSheafBoundary f
  let q := nativeSameFOriginalPushedCechCyclesSheafifyIso f
  let p := (pushedCechBaseSheafifyCounit R).app S.X₁
  let e := originalCechCokernelSquareIso (L.map c) b p q (pushedCechBaseSheafify_boundary f)
  let a := PreservesCokernel.iso L c
  have hπ : cokernel.π (L.map c) ≫ e.hom = q.hom ≫ cokernel.π b :=
    originalCechCokernelSquareIso_π (L.map c) b p q (pushedCechBaseSheafify_boundary f)
  change L.map (cokernel.π c) ≫ (a.hom ≫ e.hom) = q.hom ≫ cokernel.π b
  calc
    _ = (L.map (cokernel.π c) ≫ a.hom) ≫ e.hom := (Category.assoc _ _ _).symm
    _ = cokernel.π (L.map c) ≫ e.hom :=
      congrArg (fun z => z ≫ e.hom) (PreservesCokernel.π_iso_hom L c)
    _ = _ := hπ

#print axioms nativeSameFOriginalPushedCechHOneSheafifyIso
#print axioms nativeSameFOriginalPushedCechHOneSheafifyIso_class
end HigherReconstruction.D5ActualAffine
end
