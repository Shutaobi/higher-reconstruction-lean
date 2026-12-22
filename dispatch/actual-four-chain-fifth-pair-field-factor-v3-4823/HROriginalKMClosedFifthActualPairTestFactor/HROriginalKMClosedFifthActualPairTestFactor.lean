import HROriginalKMClosedFibrePairTestOver
import HROriginalKMClosedFifthNativeCechReads

/-! Factor any test of a true original pair through its correct fifth
component overlap: its single common torus, except for the V₂–V₃
pair, where the exact common test is the whole right affine line. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev fifthActualTorusPairTest (a b : Option (Fin 5)) :
    lineCommon K ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) a b :=
  publishedClosedFibrePairTest K c i hi (fifthClosedTorusTest K c i hi a) (fifthClosedTorusTest K c i hi b)
    (fifthClosedTorusTest_agrees K c i hi a b)

private theorem fifthActualPair_eq_from_torus {W : Scheme.{u}} (a b : Option (Fin 5))
    (t : W ⟶ markedP1 K) (q : W ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) a b)
    (h : t ≫ closedFirstRatioComponentToActualFibre K c i hi =
      q ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) a b ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) a)
    (v : W ⟶ lineCommon K) (hv : v ≫ closedFirstRatioTorusIncl K = t) :
    q = v ≫ fifthActualTorusPairTest K c i hi a b := by
  apply publishedClosedFibrePair_hom_ext_over K c i hi a b
  rw [←h, Category.assoc, ←Category.assoc (fifthActualTorusPairTest K c i hi a b),
    publishedClosedFibrePairTest_fst, fifthClosedTorusTest_over, ←Category.assoc, hv]

private theorem fifthActualPair_factor_from_firstTorus {W : Scheme.{u}} (r : Fin 5) (b : Option (Fin 5))
    (hr : r=0 ∨ r=1 ∨ r=4)
    (t : W ⟶ markedP1 K) (q : W ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) (some r) b)
    (h : t ≫ closedFirstRatioComponentToActualFibre K c i hi =
      q ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some r) b ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)) :
    ∃ v : W ⟶ lineCommon K, q = v ≫ fifthActualTorusPairTest K c i hi (some r) b := by
  let P := closedFirstRatioWhole_torus_cartesian K c i hi r hr
  let f := q ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some r) b
  have h' : t ≫ closedFirstRatioComponentToActualFibre K c i hi =
      f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r) := by
    simpa only [f,Category.assoc] using h
  let v := P.lift t f h'
  exact ⟨v,fifthActualPair_eq_from_torus K c i hi (some r) b t q h v (P.lift_fst t f h')⟩

private theorem fifthActualPair_factor_from_secondTorus {W : Scheme.{u}} (a : Option (Fin 5)) (r : Fin 5)
    (hr : r=0 ∨ r=1 ∨ r=4)
    (t : W ⟶ markedP1 K) (q : W ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) a (some r))
    (h : t ≫ closedFirstRatioComponentToActualFibre K c i hi =
      q ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) a (some r) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) a) :
    ∃ v : W ⟶ lineCommon K, q = v ≫ fifthActualTorusPairTest K c i hi a (some r) := by
  let P := closedFirstRatioWhole_torus_cartesian K c i hi r hr
  let f := q ≫ publishedCompletedNamedFibrePairSnd K c i hi (residue c) a (some r)
  have h' : t ≫ closedFirstRatioComponentToActualFibre K c i hi =
      f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r) := by
    simpa only [f,Category.assoc] using h.trans (publishedClosedFibrePair_test_over_snd K c i hi a (some r) q)
  let v := P.lift t f h'
  exact ⟨v,fifthActualPair_eq_from_torus K c i hi a (some r) t q h v (P.lift_fst t f h')⟩

theorem fifthActualPair_factorVV_torus {W : Scheme.{u}} (r s : Fin 5) (hrs : r<s) (hex : ¬ (r=2 ∧ s=3))
    (t : W ⟶ markedP1 K) (q : W ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) (some r) (some s))
    (h : t ≫ closedFirstRatioComponentToActualFibre K c i hi =
      q ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some r) (some s) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)) :
    ∃ v : W ⟶ lineCommon K, q = v ≫ fifthActualTorusPairTest K c i hi (some r) (some s) := by
  have hr : (r=0 ∨ r=1 ∨ r=4) ∨ (s=0 ∨ s=1 ∨ s=4) := by
    fin_cases r <;> fin_cases s <;> simp_all
  exact hr.elim
    (fun h₀ => fifthActualPair_factor_from_firstTorus K c i hi r (some s) h₀ t q h)
    (fun h₁ => fifthActualPair_factor_from_secondTorus K c i hi (some r) s h₁ t q h)

theorem fifthActualPair_factorVV_right {W : Scheme.{u}}
    (t : W ⟶ markedP1 K) (q : W ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) (some 2) (some 3))
    (h : t ≫ closedFirstRatioComponentToActualFibre K c i hi =
      q ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some 2) (some 3) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2)) :
    ∃ v : W ⟶ lineAffine K, q = v ≫ closedFirstRatioVTwoVThreeCommon K c i hi := by
  let P := closedFirstRatioWhole_VTwo_cartesian K c i hi
  let f := q ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some 2) (some 3)
  have h' : t ≫ closedFirstRatioComponentToActualFibre K c i hi =
      f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2) := by
    simpa only [f,Category.assoc] using h
  let v := P.lift t f h'
  refine ⟨v,publishedClosedFibrePair_hom_ext_over K c i hi (some 2) (some 3) ?_⟩
  have hv : v ≫ closedFirstRatioComponentRight K c i hi = f := P.lift_snd t f h'
  calc
    _ = f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some 2) := Category.assoc _ _ _
    _ = _ := by rw [←hv]; simp only [Category.assoc,closedFirstRatioVTwoVThreeCommon_fst]

private theorem fifthActualPair_sixth_from_rightHalf {W : Scheme.{u}} (r : Fin 5)
    (m : lineAffine K ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) (some r))
    (P : IsPullback (lineInclude K true) m (closedFirstRatioComponentToActualFibre K c i hi)
      (publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)))
    (t : W ⟶ markedP1 K) (q : W ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) (some r) none)
    (h : t ≫ closedFirstRatioComponentToActualFibre K c i hi =
      q ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some r) none ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)) :
    ∃ v : W ⟶ lineCommon K, q = v ≫ fifthActualTorusPairTest K c i hi (some r) none := by
  let F := closedFirstRatioComponentToActualFibre K c i hi
  let Q := closedFirstRatioWhole_sixth_cartesian K c i hi
  let f := q ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some r) none
  let g := q ≫ publishedCompletedNamedFibrePairSnd K c i hi (residue c) (some r) none
  have h₁ : t ≫ F = f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r) := by
    simpa only [F,f,Category.assoc] using h
  have h₀ : t ≫ F = g ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) none := by
    simpa only [F,g,Category.assoc] using h.trans (publishedClosedFibrePair_test_over_snd K c i hi (some r) none q)
  let L := Q.lift t g h₀
  let R := P.lift t f h₁
  have e : L ≫ lineInclude K false = R ≫ lineInclude K true := (Q.lift_fst t g h₀).trans (P.lift_fst t f h₁).symm
  let v := (lineChart_pair K).lift L R e
  have hv : v ≫ closedFirstRatioTorusIncl K = t := by
    change v ≫ (lineLeft K ≫ lineInclude K false) = t
    rw [←Category.assoc, (lineChart_pair K).lift_fst L R e, Q.lift_fst t g h₀]
  exact ⟨v,fifthActualPair_eq_from_torus K c i hi (some r) none t q h v hv⟩

theorem fifthActualPair_factorSixth {W : Scheme.{u}} (r : Fin 5)
    (t : W ⟶ markedP1 K) (q : W ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) (some r) none)
    (h : t ≫ closedFirstRatioComponentToActualFibre K c i hi =
      q ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) (some r) none ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)) :
    ∃ v : W ⟶ lineCommon K, q = v ≫ fifthActualTorusPairTest K c i hi (some r) none := by
  by_cases h₂ : r=2
  · subst r
    exact fifthActualPair_sixth_from_rightHalf K c i hi 2 _ (closedFirstRatioWhole_VTwo_cartesian K c i hi) t q h
  · by_cases h₃ : r=3
    · subst r
      exact fifthActualPair_sixth_from_rightHalf K c i hi 3 _ (closedFirstRatioWhole_VThree_cartesian K c i hi) t q h
    · have hr : r=0 ∨ r=1 ∨ r=4 := by fin_cases r <;> simp_all
      exact fifthActualPair_factor_from_firstTorus K c i hi r none hr t q h

#print axioms fifthActualPair_factorVV_torus
#print axioms fifthActualPair_factorVV_right
#print axioms fifthActualPair_factorSixth
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
