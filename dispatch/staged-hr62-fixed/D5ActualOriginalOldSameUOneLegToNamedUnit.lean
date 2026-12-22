import D5ActualOriginalOldSameUOneLegToNamedIso
import D5ActualBundleTransportRoundtripIso

/-! The comparison takes the actual one-leg section unit to the
actual named two-leg section unit on the original old resolution. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u v u' v'

private theorem inverse_counit_unit {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    (E : C ≌ D) (T : D) :
    E.unitIso.hom.app (E.inverse.obj T) ≫ E.inverse.map (E.counitIso.hom.app T) =
      𝟙 (E.inverse.obj T) := by
  let a := E.inverse.map (E.counitIso.inv.app T)
  let b := E.unitIso.inv.app (E.inverse.obj T)
  let c := E.unitIso.hom.app (E.inverse.obj T)
  let d := E.inverse.map (E.counitIso.hom.app T)
  have hab : a ≫ b = 𝟙 (E.inverse.obj T) := E.symm.functor_unitIso_comp T
  have hbc : b ≫ c = 𝟙 ((E.functor ⋙ E.inverse).obj (E.inverse.obj T)) :=
    (E.unitIso.app (E.inverse.obj T)).inv_hom_id
  have had : a ≫ d = 𝟙 (E.inverse.obj T) := by
    change E.inverse.map (E.counitIso.inv.app T) ≫
      E.inverse.map (E.counitIso.hom.app T) = 𝟙 (E.inverse.obj T)
    rw [← E.inverse.map_comp]
    exact (congrArg (fun f : T ⟶ T => E.inverse.map f)
      (E.counitIso.app T).inv_hom_id).trans (E.inverse.map_id T)
  change c ≫ d = 𝟙 (E.inverse.obj T)
  calc
    _ = (a ≫ b) ≫ (c ≫ d) := by rw [hab, Category.id_comp]
    _ = a ≫ ((b ≫ c) ≫ d) := by simp only [Category.assoc]
    _ = _ := by rw [hbc, Category.id_comp, had]

variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldSameUOneLegToNamedIso_unit
    (U : (independentOldRawScheme K).Modules) :
    (nativeActualBundleTransportIsoUnit (nativeToIndependentOldRawIso K) U).toDirectImageHom ≫
      (nativeActualModuleDirectImageFunctor (nativeToIndependentOldRawIso K).hom).map
        (nativeD5OriginalOldSameUOneLegToNamedIso K U).hom =
      (nativeD5IndependentOldActualGraph_pinnedChosenUnit K U).toDirectImageHom := by
  let e := nativeToIndependentOldRawIso K
  let E := nativeActualBundleTransportModuleEquivalence e
  let T := (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U
  let a : U ≅ E.inverse.obj T := nativeD5OriginalOldSameUPinnedDirectImageIso K U
  have hη : E.unitIso.hom.app U = (nativeActualBundleTransportIsoUnit e U).toDirectImageHom :=
    nativeActualBundleTransportRoundtripIso_hom e U
  have ha : a.hom = (nativeD5IndependentOldActualGraph_pinnedChosenUnit K U).toDirectImageHom :=
    nativeD5OriginalOldSameUPinnedDirectImageIso_hom K U
  have hn : a.hom ≫ E.unitIso.hom.app (E.inverse.obj T) =
      E.unitIso.hom.app U ≫ E.inverse.map (E.functor.map a.hom) :=
    E.unitIso.hom.naturality a.hom
  change (nativeActualBundleTransportIsoUnit e U).toDirectImageHom ≫
      E.inverse.map (E.functor.map a.hom ≫ E.counitIso.hom.app T) =
    (nativeD5IndependentOldActualGraph_pinnedChosenUnit K U).toDirectImageHom
  rw [← hη, ← ha, E.inverse.map_comp, ← Category.assoc, ← hn, Category.assoc,
    inverse_counit_unit E T, Category.comp_id]

#print axioms nativeD5OriginalOldSameUOneLegToNamedIso_unit
end HigherReconstruction.D5ActualAffine
end
