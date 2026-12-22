import D5ActualKMSpinPlusWallSourceOpenMaps
import HROriginalKMOpenIntersection

/-! The exact spin-plus source common is the actual intersection of D(P_uH)
and D(u) in the ordinary affine line. No pointwise substitute for pullback. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme Polynomial
open AlgebraicGeometry.Scheme.HROriginalKMOpenIntersection
universe u
variable (K : Type u) [Field K]

abbrev ActualKMSpinPlusWallSourcePolynomial := Polynomial (ActualKMSpinPlusWallBase K)

theorem actualKMSpinPlusWallMixed_affine_fst :
    exactSpecMap (actualKMSpinPlusWallUOpenToMixed K) ≫
      exactPrincipalSpec (actualKMSpinPlusWallUSixthDenom K) =
      exactPrincipalSpec ((X : ActualKMSpinPlusWallSourcePolynomial K) * actualKMSpinPlusWallUSixthDenom K) := by
  let P := ActualKMSpinPlusWallSourcePolynomial K
  let Q := ActualKMSpinPlusWallUMixed K
  have h : (actualKMSpinPlusWallUOpenToMixed K).comp (algebraMap P (ActualKMSpinPlusWallUSixthOpen K)) =
      (algebraMap P Q) :=
    RingHom.ext (actualKMSpinPlusWallUOpenToMixed_read K)
  simpa only [exactPrincipalSpec, exactSpecMap, ← Spec.map_comp, CommRingCat.ofHom_comp] using
    congrArg (fun f : P →+* Q => Spec.map (CommRingCat.ofHom f)) h

theorem actualKMSpinPlusWallMixed_affine_snd :
    exactSpecMap (actualKMSpinPlusWallMixedFromOrdinaryLaurent K) ≫
      exactPrincipalSpec (X : ActualKMSpinPlusWallSourcePolynomial K) =
      exactPrincipalSpec ((X : ActualKMSpinPlusWallSourcePolynomial K) * actualKMSpinPlusWallUSixthDenom K) := by
  let P := ActualKMSpinPlusWallSourcePolynomial K
  let Q := ActualKMSpinPlusWallUMixed K
  have h : (actualKMSpinPlusWallMixedFromOrdinaryLaurent K).comp (algebraMap P (Localization.Away (X : P))) =
      (algebraMap P Q) :=
    RingHom.ext (actualKMSpinPlusWallMixedFromOrdinaryLaurent_read K)
  simpa only [exactPrincipalSpec, exactSpecMap, ← Spec.map_comp, CommRingCat.ofHom_comp] using
    congrArg (fun f : P →+* Q => Spec.map (CommRingCat.ofHom f)) h

theorem actualKMSpinPlusWallMixed_affine_isPullback :
    IsPullback (exactSpecMap (actualKMSpinPlusWallUOpenToMixed K))
      (exactSpecMap (actualKMSpinPlusWallMixedFromOrdinaryLaurent K))
      (exactPrincipalSpec (actualKMSpinPlusWallUSixthDenom K))
      (exactPrincipalSpec (X : ActualKMSpinPlusWallSourcePolynomial K)) := by
  let P := ActualKMSpinPlusWallSourcePolynomial K
  let x : P := X
  let d := actualKMSpinPlusWallUSixthDenom K
  let l := exactSpecMap (actualKMSpinPlusWallUOpenToMixed K)
  let r := exactSpecMap (actualKMSpinPlusWallMixedFromOrdinaryLaurent K)
  let j := exactPrincipalSpec d
  let k := exactPrincipalSpec x
  letI : IsOpenImmersion l := actualKMSpinPlusWallUOpenToMixed_isOpen K
  letI : IsOpenImmersion j := exactPrincipalSpec_open d
  letI : IsOpenImmersion k := exactPrincipalSpec_open x
  have hL : l ≫ j = exactPrincipalSpec (x*d) := actualKMSpinPlusWallMixed_affine_fst K
  have hR : r ≫ k = exactPrincipalSpec (x*d) := actualKMSpinPlusWallMixed_affine_snd K
  refine isPullback_of_actual_range l r j k (hL.trans hR.symm) ?_
  apply TopologicalSpace.Opens.ext
  change Set.range (l ≫ j).base = Set.range j.base ∩ Set.range k.base
  rw [hL]
  change Set.range (exactPrincipalSpec (x*d)).base =
    Set.range (exactPrincipalSpec d).base ∩ Set.range (exactPrincipalSpec x).base
  rw [exactPrincipalSpec_range (x*d), exactPrincipalSpec_range d, exactPrincipalSpec_range x]
  ext a
  change x*d ∉ a.asIdeal ↔ d ∉ a.asIdeal ∧ x ∉ a.asIdeal
  constructor
  · intro h
    exact ⟨fun hd => h (a.asIdeal.mul_mem_left x hd),
      fun hx => h (a.asIdeal.mul_mem_right d hx)⟩
  · rintro ⟨hd, hx⟩ hm
    exact (a.isPrime.mem_or_mem hm).elim hx hd

#print axioms actualKMSpinPlusWallMixed_affine_fst
#print axioms actualKMSpinPlusWallMixed_affine_snd
#print axioms actualKMSpinPlusWallMixed_affine_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
