import HROriginalKMSecondSixthGlue

/-!
All ordered pair intersections of the same literal six-chart second
model. Two v charts keep their exact native switched localization;
a v chart and the sixth use the same OldVDenseU; the sixth diagonal
is its actual identity. The composition proofs use the real open
monomorphisms and genuine pullback pasting.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixPairPullbacks

open W4Universal UniversalResidual HROriginalSecondToFirst HROriginalSecondPivotCommon HROriginalSecondSixthGlue HROriginalFirstRefinement
open OriginalRatioAmbient.HROriginalSecondVAtlasPairs OriginalRatioAmbient.HROriginalSecondVAtlasGlue
open OriginalRatioAmbient.HROriginalSecondVAtlasCommonGlued
universe u
variable (K : Type u) [Field K] [CharZero K]

attribute [local instance] oldVDenseUToPu_open oldCommonToVAtlas_open

theorem literalSix_vv_pullback (r s : Fin 5) :
    IsPullback (vAtlasF K r s) (vAtlasT K r s ≫ vAtlasF K s r)
      (literalSixChartIncl K (some r)) (literalSixChartIncl K (some s)) := by
  let j := includeChart (oldCommonToVAtlas K) (oldVDenseUToPu K) false
  letI : IsOpenImmersion j := includeChart_open _ _ false
  have h : IsPullback (𝟙 (vAtlasChart K r)) (vOriginalIncl K r)
      (vOriginalIncl K r ≫ j) j := IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp]⟩
  simpa only [Category.comp_id, literalSixChartIncl, j] using
    (vOriginalPairPullback K r s).paste_horiz h

theorem literalSix_vSixth_pullback (r : Fin 5) :
    IsPullback (commonToPivot K r) (oldVDenseUToPu K)
      (literalSixChartIncl K (some r)) (literalSixChartIncl K none) := by
  letI := vOriginalIncl_open K r
  have h : IsPullback (commonToPivot K r) (𝟙 _) (vOriginalIncl K r) (oldCommonToVAtlas K) :=
    IsPullback.of_vert_isIso_mono ⟨(oldCommonToVAtlas_from_each K r).trans (Category.id_comp _).symm⟩
  simpa only [Category.id_comp, literalSixChartIncl] using h.paste_vert (literalSixChartCommonPullback K)

theorem literalSix_sixthSelf_pullback :
    IsPullback (𝟙 (chart K none)) (𝟙 (chart K none)) (literalSixChartIncl K none) (literalSixChartIncl K none) := by
  letI := literalSixChartIncl_open K none
  exact IsPullback.of_horiz_isIso_mono ⟨rfl⟩

def literalSixPairChart : Option (Fin 5) → Option (Fin 5) → Scheme.{u}
  | some r, some s => vAtlasPair K r s
  | some _, none => Spec (.of (OldVDenseU K))
  | none, some _ => Spec (.of (OldVDenseU K))
  | none, none => chart K none

def literalSixPairFst : (i j : Option (Fin 5)) → literalSixPairChart K i j ⟶ chart K i
  | some r, some s => vAtlasF K r s
  | some r, none => commonToPivot K r
  | none, some _ => oldVDenseUToPu K
  | none, none => 𝟙 _

def literalSixPairSnd : (i j : Option (Fin 5)) → literalSixPairChart K i j ⟶ chart K j
  | some r, some s => vAtlasT K r s ≫ vAtlasF K s r
  | some _, none => oldVDenseUToPu K
  | none, some r => commonToPivot K r
  | none, none => 𝟙 _

theorem literalSixPairPullback (i j : Option (Fin 5)) :
    IsPullback (literalSixPairFst K i j) (literalSixPairSnd K i j)
      (literalSixChartIncl K i) (literalSixChartIncl K j) := by
  cases i with
  | none =>
    cases j with
    | none => exact literalSix_sixthSelf_pullback K
    | some r => exact (literalSix_vSixth_pullback K r).flip
  | some r =>
    cases j with
    | none => exact literalSix_vSixth_pullback K r
    | some s => exact literalSix_vv_pullback K r s

#print axioms literalSix_vv_pullback
#print axioms literalSix_vSixth_pullback
#print axioms literalSix_sixthSelf_pullback
#print axioms literalSixPairPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixPairPullbacks
