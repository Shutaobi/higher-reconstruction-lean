import HROriginalKMPrincipalRingScheme

/-! Native principal-open base-change squares, proven by actual range
pullback and the original commutative square.  Only the pullback of an
open immersion is used: there is no appeal to Γ ⊣ Spec. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingPullback

open HROriginalKMPrincipalRingScheme
universe u

variable {R B R' B' : Type u} [CommRing R] [CommRing B] [CommRing R'] [CommRing B']
variable (d : R) (p : R →+* B) (r : R →+* R') (p' : R' →+* B') (q : B →+* B')
variable (e : Localization.Away d ≃+* B) (e' : Localization.Away (r d) ≃+* B')
variable (he : e.toRingHom.comp (algebraMap R (Localization.Away d)) = p)
variable (he' : e'.toRingHom.comp (algebraMap R' (Localization.Away (r d))) = p')
variable (hw : q.comp p = p'.comp r)

include he he' in
theorem principalAffinePreimage :
    Set.range (exactSpecMap p').base = (exactSpecMap r).base ⁻¹' Set.range (exactSpecMap p).base := by
  rw [exactSpec_principalRange p' (r d) e' he', exactSpec_principalRange p d e he]
  ext x
  change r d ∉ x.asIdeal ↔ d ∉ x.asIdeal.comap r
  rw [Ideal.mem_comap]

include hw in
theorem principalAffineSquare :
    exactSpecMap p' ≫ exactSpecMap r = exactSpecMap q ≫ exactSpecMap p := by
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hw]

include he in
private theorem oldOpen : IsOpenImmersion (exactSpecMap p) :=
  exactSpec_principalOpen p d e he

include he' in
private theorem changedOpen : IsOpenImmersion (exactSpecMap p') :=
  exactSpec_principalOpen p' (r d) e' he'

include he' in
private def principalAffinePB :
    letI : IsOpenImmersion (exactSpecMap p) := oldOpen d p e he
    Spec (CommRingCat.of B') ≅ pullback (exactSpecMap r) (exactSpecMap p) := by
  letI : IsOpenImmersion (exactSpecMap p) := oldOpen d p e he
  letI : IsOpenImmersion (exactSpecMap p') := changedOpen d r p' e' he'
  exact IsOpenImmersion.isoOfRangeEq (exactSpecMap p')
    (pullback.fst (exactSpecMap r) (exactSpecMap p)) (by
      rw [IsOpenImmersion.range_pullback_fst_of_right]
      exact principalAffinePreimage d p r p' e e' he he')

include he he' hw in
theorem principalAffine_isPullback :
    IsPullback (exactSpecMap p') (exactSpecMap q) (exactSpecMap r) (exactSpecMap p) := by
  letI : IsOpenImmersion (exactSpecMap p) := oldOpen d p e he
  letI : IsOpenImmersion (exactSpecMap p') := changedOpen d r p' e' he'
  let n := principalAffinePB d p r p' e e' he he'
  have hf : n.hom ≫ pullback.fst (exactSpecMap r) (exactSpecMap p) = exactSpecMap p' :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hs : n.hom ≫ pullback.snd (exactSpecMap r) (exactSpecMap p) = exactSpecMap q := by
    rw [← cancel_mono (exactSpecMap p), Category.assoc, ← pullback.condition]
    rw [← Category.assoc, hf]
    exact principalAffineSquare p r p' q hw
  refine (IsPullback.of_hasPullback (exactSpecMap r) (exactSpecMap p)).of_iso
    n.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [← hf, Category.assoc]
  · simp [← hs, Category.assoc]
  · simp
  · simp

#print axioms principalAffinePreimage
#print axioms principalAffineSquare
#print axioms principalAffine_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingPullback
