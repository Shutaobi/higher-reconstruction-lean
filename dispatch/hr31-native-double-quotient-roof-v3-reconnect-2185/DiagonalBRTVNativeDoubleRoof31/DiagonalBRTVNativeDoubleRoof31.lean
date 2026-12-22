import HigherReconstruction.DiagonalBRTVNativeRightRoofCriterion31
import HigherReconstruction.DiagonalBRTVNativeLeftRoof31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! Native roofs for the second ordinary localization. Every first
localized arrow already has the checked 1600 native roof. If its image
is inverted, its inverse is the same roof with the legs interchanged.
The second localization's actual generation lemma then covers every
arrow. No saturation claim about perfect cones is added as a premise. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeDoubleRoof
open CategoryTheory
open HigherReconstruction.DiagonalTower.NativeRightRoof
universe u v w
variable (R : Type u) [CommRing R]

local notation "Q" => qAc R ⋙ qPerf31 R

theorem actualRightRoof_qPerfMap31 {A B : BoundedCoh R}
    (f : (qAc R).obj A ⟶ (qAc R).obj B) :
    ActualRightRoof31 Q ((qPerf31 R).map f) := by
  obtain ⟨Z,a,s,hs,hf⟩ := NativeLeftRoof31.every_arrow_has_native_left_roof f
  letI : IsIso ((qAc R).map s) := qAc_inverts s hs
  refine ⟨Z,s,a,?_,?_⟩
  · change IsIso ((qPerf31 R).map ((qAc R).map s))
    infer_instance
  · exact (((qPerf31 R).map_comp f ((qAc R).map s)).symm).trans
      (congrArg (fun z => (qPerf31 R).map z) hf)

private theorem actualRightRoof_inv31 {A B : BoundedCoh R}
    (f : (Q).obj A ⟶ (Q).obj B) (hf : IsIso f) (hr : ActualRightRoof31 Q f) :
    letI : IsIso f := hf
    ActualRightRoof31 Q (inv f) := by
  obtain ⟨Z,s,a,hs,h₀⟩ := hr
  letI : IsIso f := hf
  letI : IsIso ((Q).map s) := hs
  have ha : IsIso ((Q).map a) := h₀ ▸ (inferInstance : IsIso (f ≫ (Q).map s))
  refine ⟨Z,a,s,ha,?_⟩
  rw [← h₀,← Category.assoc,IsIso.inv_hom_id,Category.id_comp]

abbrev objects31 :=
  (Localization.Construction.objEquiv (quasiIso R)).trans
    (Localization.Construction.objEquiv (perfectConeDerived31 R))

def actualDoubleRoof31 : MorphismProperty (SecondDerived31 R) :=
  fun X Y f => ActualRightRoof31 Q (A:=(objects31 R).symm X) (B:=(objects31 R).symm Y)
    (eqToHom ((objects31 R).right_inv X) ≫ f ≫ eqToHom ((objects31 R).right_inv Y).symm)

theorem actualDoubleRoof_onNative31 {A B : BoundedCoh R} (f : (Q).obj A ⟶ (Q).obj B) :
    (actualDoubleRoof31 R) f ↔ ActualRightRoof31 Q f := by
  change ActualRightRoof31 Q
      (eqToHom (rfl : (Q).obj A = (Q).obj A) ≫ f ≫ eqToHom (rfl : (Q).obj B = (Q).obj B))
    ↔ ActualRightRoof31 Q f
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]

variable {W : Type v} [Category.{w} W] (E : SecondDerived31 R ⥤ W)
variable (cover : TargetRightRoofCover31 (qAc R ⋙ qPerf31 R) E)
variable (detect : TargetRawEqualityDetect31 (qAc R ⋙ qPerf31 R) E)
include cover detect

theorem actualDoubleRoof_stable31 : (actualDoubleRoof31 R).IsStableUnderComposition where
  comp_mem := by
    intro X Y Z f g hf hg
    obtain ⟨A,rfl⟩ := (objects31 R).surjective X
    obtain ⟨B,rfl⟩ := (objects31 R).surjective Y
    obtain ⟨C,rfl⟩ := (objects31 R).surjective Z
    exact (actualDoubleRoof_onNative31 R (A:=A) (B:=C) (f ≫ g)).2
      (actualRightRoof_comp31 Q E cover detect
        ((actualDoubleRoof_onNative31 R (A:=A) (B:=B) f).1 hf)
        ((actualDoubleRoof_onNative31 R (A:=B) (B:=C) g).1 hg))

theorem actualDoubleRoof_top31 : actualDoubleRoof31 R = ⊤ := by
  letI := actualDoubleRoof_stable31 R E cover detect
  apply Localization.Construction.morphismProperty_is_top (W:=perfectConeDerived31 R)
  · intro X Y f
    obtain ⟨A,rfl⟩ := (NativeLeftRoof31.objects R).surjective X
    obtain ⟨B,rfl⟩ := (NativeLeftRoof31.objects R).surjective Y
    exact (actualDoubleRoof_onNative31 R (A:=A) (B:=B) ((qPerf31 R).map f)).2
      (actualRightRoof_qPerfMap31 R f)
  · intro X Y f hf
    obtain ⟨A,rfl⟩ := (NativeLeftRoof31.objects R).surjective X
    obtain ⟨B,rfl⟩ := (NativeLeftRoof31.objects R).surjective Y
    letI : IsIso ((qPerf31 R).map f) := (perfectConeDerived31 R).Q_inverts f hf
    let u := (qPerf31 R).map f
    let v := Localization.Construction.wInv f hf
    have hv : u ≫ v = 𝟙 _ := (Localization.Construction.wIso f hf).hom_inv_id
    have he : inv u = v := by
      calc
        _ = inv u ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = inv u ≫ (u ≫ v) := by rw [hv]
        _ = _ := by rw [← Category.assoc,IsIso.inv_hom_id,Category.id_comp]
    apply (actualDoubleRoof_onNative31 R (A:=B) (B:=A) v).2
    rw [← he]
    exact actualRightRoof_inv31 R u inferInstance (actualRightRoof_qPerfMap31 R f)

theorem actualDoubleRoof_every31 {A B : BoundedCoh R} (f : (Q).obj A ⟶ (Q).obj B) :
    ActualRightRoof31 Q f := by
  apply (actualDoubleRoof_onNative31 R f).1
  rw [actualDoubleRoof_top31 R E cover detect]
  exact MorphismProperty.top_apply f

#print axioms actualRightRoof_qPerfMap31
#print axioms actualDoubleRoof_top31
#print axioms actualDoubleRoof_every31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeDoubleRoof
end
