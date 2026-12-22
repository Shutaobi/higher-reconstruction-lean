import HigherReconstruction.HHBCKProjectiveRead
import HigherReconstruction.HHBarNormalGrading

/-! §4: the actual normalized right bar realizes the localization map.
No resolution or localization-comparison hypothesis is an argument. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory HHArityCone BarCoderivation
universe u
variable {k A R Q S : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup S] [Module k S] {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)

theorem normal_indep : iSupIndep (normalResolution P U).dg.weight :=
  ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
    (normalWeight P S)).mp (Normal.internal P S)).1

def barObj : Obj P := resolutionObj (normalResolution P U) (normal_indep P U)

theorem bar_projective : (barObj P U).dg.KProjective :=
  normal_projective P U

theorem bar_post : Colocal.postBij (quasi P) (barObj P U) :=
  projective_post (K:=barObj P U) (bar_projective P U)

theorem bar_bijective (Z : Obj P) :
    Function.Bijective (fun f : barObj P U ⟶ Z => (L P).map f) :=
  projective_read (K:=barObj P U) (bar_projective P U) Z

def barRead (Z : Obj P) :
    (barObj P U ⟶ Z) ≃ ((L P).obj (concentratedObj P U) ⟶ (L P).obj Z) :=
  additionlessLocalizedRead (normalResolution P U) (normal_indep P U) Z (bar_bijective P U Z)

def barAug : Closed (barObj P U) (concentratedObj P U) :=
  augmentation (normalResolution P U) (normal_indep P U)

theorem barAug_eq : (barAug P U).f = normalAug P U := rfl

theorem barAug_quasi : quasi P (asClass (barAug P U)) :=
  augmentation_quasi (normalResolution P U) (normal_indep P U)

theorem barRead_unique (Z : Obj P) (f : barObj P U ⟶ Z)
    (g : (L P).obj (concentratedObj P U) ⟶ (L P).obj Z) :
    (L P).map (asClass (barAug P U)) ≫ g = (L P).map f ↔ g = barRead P U Z f := by
  have e : (L P).map (asClass (barAug P U)) ≫ barRead P U Z f = (L P).map f :=
    augmentation_factor (normalResolution P U) (normal_indep P U) Z (bar_bijective P U Z) f
  haveI : IsIso ((L P).map (asClass (barAug P U))) :=
    MorphismProperty.Q_inverts (quasi P) _ (barAug_quasi P U)
  rw [← e, cancel_epi]

#print axioms normal_indep
#print axioms bar_projective
#print axioms bar_post
#print axioms bar_bijective
#print axioms barAug_eq
#print axioms barAug_quasi
#print axioms barRead_unique
end HigherReconstruction.HHBarMap.LiteralK
end
