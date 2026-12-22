import HigherReconstruction.DiagonalBRTVCWOmegaCor93OrdinaryApproxLimit31

/-! Ordinary maps for the published composite ιΘ, represented after
one literal Eq. (9.1) transition. Its identification with the actual
native Θ functor is an internal proof, not part of the external
Corollary 9.3 input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh
open DiagonalClasses (cls onH)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularHom (ofStage)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

def cw93PublicationOrdinaryMap31 (f : A ⟶ B) :
    (nativeThetaHZeroFunctor31 k).obj A ⟶ (nativeThetaHZeroFunctor31 k).obj B :=
  onH (ofStage k A B 1) 0 (cls (stageComplex k A B 1) 0 (nativeCW93OrdinaryApprox31 k f 1))

theorem cw93PublicationOrdinaryMap_eq_native31 (f : A ⟶ B) :
    cw93PublicationOrdinaryMap31 k f = (nativeThetaHZeroFunctor31 k).map f :=
  (nativeCW93OrdinaryApprox_read31 k f 1).symm

def cw93PublicationOrdinaryFunctor31 : BoundedCoh R ⥤ ActualSYHZeroObj31 k R where
  obj A := ⟨A⟩
  map f := cw93PublicationOrdinaryMap31 k f
  map_id A :=
    (cw93PublicationOrdinaryMap_eq_native31 k (𝟙 A)).trans ((nativeThetaHZeroFunctor31 k).map_id A)
  map_comp f g :=
    (cw93PublicationOrdinaryMap_eq_native31 k (f ≫ g)).trans
      (((nativeThetaHZeroFunctor31 k).map_comp f g).trans
        (congrArg₂ (· ≫ ·) (cw93PublicationOrdinaryMap_eq_native31 k f).symm
          (cw93PublicationOrdinaryMap_eq_native31 k g).symm))

theorem cw93PublicationOrdinaryFunctor_eq_native31 :
    cw93PublicationOrdinaryFunctor31 k (R:=R) = nativeThetaHZeroFunctor31 k := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro A B f
  first
  | exact cw93PublicationOrdinaryMap_eq_native31 k f
  | simpa only [eqToHom_refl,Category.id_comp,Category.comp_id] using
      cw93PublicationOrdinaryMap_eq_native31 k f

#print axioms cw93PublicationOrdinaryMap_eq_native31
#print axioms cw93PublicationOrdinaryFunctor_eq_native31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
