import HROriginalKMPublishedCompletedNamedFibrePair

/-! Compare compatible Scheme tests of the same actual closed-fibre
pair. Since both named chart maps into the fibre are mono, the
whole pair test is determined by its one arrow into the fibre. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {W : Scheme.{u}} (a b : Option (Fin 5))

theorem publishedClosedFibrePair_test_over_snd
    (q : W ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) a b) :
    q ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) a b ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) a =
      q ≫ publishedCompletedNamedFibrePairSnd K c i hi (residue c) a b ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) b :=
  congrArg (fun t => q ≫ t) (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) a b).w

theorem publishedClosedFibrePair_hom_ext_over
    {u₀ u₁ : W ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) a b}
    (h : u₀ ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) a b ≫
          publishedCompletedNamedFibreChartIncl K c i hi (residue c) a =
         u₁ ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) a b ≫
          publishedCompletedNamedFibreChartIncl K c i hi (residue c) a) :
    u₀ = u₁ := by
  let P := publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) a b
  let j₀ := publishedCompletedNamedFibreChartIncl K c i hi (residue c) a
  let j₁ := publishedCompletedNamedFibreChartIncl K c i hi (residue c) b
  letI : IsOpenImmersion j₀ := publishedCompletedNamedFibreChart_open K c i hi (residue c) a
  letI : IsOpenImmersion j₁ := publishedCompletedNamedFibreChart_open K c i hi (residue c) b
  apply P.hom_ext
  · apply (cancel_mono j₀).mp
    simpa only [Category.assoc] using h
  · apply (cancel_mono j₁).mp
    simp only [Category.assoc]
    exact (publishedClosedFibrePair_test_over_snd K c i hi a b u₀).symm.trans
      (h.trans (publishedClosedFibrePair_test_over_snd K c i hi a b u₁))

#print axioms publishedClosedFibrePair_hom_ext_over
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
