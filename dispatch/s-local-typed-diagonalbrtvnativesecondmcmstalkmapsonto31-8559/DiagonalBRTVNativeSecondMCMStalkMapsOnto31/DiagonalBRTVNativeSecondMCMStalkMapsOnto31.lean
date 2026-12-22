import HigherReconstruction.DiagonalBRTVActualAmbientPresentationOfDepth31
import HigherReconstruction.DiagonalBRTVSecondDerivedEntryCokMapsOntoFromLiteral31
import HigherReconstruction.DiagonalBRTVNativeBoundedProjectiveLiftOfAcyclicCone31

/-! The tested literal-entry fullness extends to a specified pair of
actual coherent MCM stalks through ordinary linear identifications.
This is an onto statement for the native second projection, not a
kernel statement or an assertion about raw maps of arbitrary complexes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre

open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open BoundedCoh SYStalk.OmegaCup31 FiniteQuotient.Recognition.Periodic

universe u v a b

private def mcmOnto_originalCohIso31 {R : Type u} [CommRing R]
    {M N : Coh R} (e : M.M ≃ₗ[R] N.M) :
    (⟨M⟩ : OriginalCohCat31 R) ≅ ⟨N⟩ where
  hom := e.toLinearMap
  inv := e.symm.toLinearMap
  hom_inv_id := LinearMap.ext (fun x => e.symm_apply_apply x)
  inv_hom_id := LinearMap.ext (fun x => e.apply_symm_apply x)

private theorem mcmOnto_mapAlongIso31 {C : Type u} {D : Type v}
    [CategoryTheory.Category.{a} C] [CategoryTheory.Category.{b} D]
    (G : C ⥤ D) {A₀ A₁ B₀ B₁ : C} (i : A₀ ≅ A₁) (j : B₀ ≅ B₁)
    (h : Function.Surjective (G.map (X := A₀) (Y := B₀))) :
    Function.Surjective (G.map (X := A₁) (Y := B₁)) := by
  intro x
  let i' := G.mapIso i
  let j' := G.mapIso j
  obtain ⟨f, hf⟩ := h (i'.hom ≫ x ≫ j'.inv)
  refine ⟨i.inv ≫ f ≫ j.hom, ?_⟩
  calc
    _ = i'.inv ≫ G.map f ≫ j'.hom := by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      rfl
    _ = i'.inv ≫ (i'.hom ≫ x ≫ j'.inv) ≫ j'.hom := by rw [hf]
    _ = x := by
      simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
        CategoryTheory.Category.comp_id]

theorem actualNativeSecondMCMStalkMapsOnto31
    {k I R : Type u} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
    {F : P k I} (s : Fibre k R F) (af : Affine F)
    (d : ℕ) (hcard : Fintype.card I = d + 1) (M N : Coh R)
    (hm : Subsingleton M.M ∨ Depth.AtLeast R M.M d)
    (hn : Subsingleton N.M ∨ Depth.AtLeast R N.M d) :
    Function.Surjective ((nativeSecondCoherentProjection31 R).map
      (X := (⟨M⟩ : OriginalCohCat31 R)) (Y := ⟨N⟩)) := by
  have present (U : Coh R) (hU : Subsingleton U.M ∨ Depth.AtLeast R U.M d) :
      ∃ Q : Z2.Label F, Nonempty ((s.entryCok Q.down).M ≃ₗ[R] U.M) := by
    obtain ⟨T⟩ : Nonempty (AmbientPresentationOfCoh31 s U) := by
      rcases hU with h0 | hd
      · exact ambientPresentationOfZero31 s U h0
      · exact ambientPresentationOfDepth31 s af d hcard U hd
    exact actualEntryCokOfAmbientPresentation31 s U T
  obtain ⟨Q, ⟨eM⟩⟩ := present M hm
  obtain ⟨T, ⟨eN⟩⟩ := present N hn
  have hOn : SecondDerivedEntryCokMapsOnto31 k s :=
    secondDerivedEntryCokMapsOnto_of_literalStacks0649_31 k s af
      (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R)
  exact mcmOnto_mapAlongIso31 (nativeSecondCoherentProjection31 R)
    (mcmOnto_originalCohIso31 eM) (mcmOnto_originalCohIso31 eN) (hOn Q T)

#print axioms actualNativeSecondMCMStalkMapsOnto31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
