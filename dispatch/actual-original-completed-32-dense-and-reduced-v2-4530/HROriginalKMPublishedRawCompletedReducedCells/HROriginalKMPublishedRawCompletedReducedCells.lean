import HROriginalKMPublishedCompletedRawFiveGenerators
import HROriginalKMPublishedRawFrameCompletedAtlas
import HROriginalKMReducedStructureSheaf
import HROriginalKMPublishedCompletedSourceStalkDomain
import Mathlib.Algebra.Ring.Hom.InjSurj

/-! Reducedness on the genuine independently completed 2×16 graph
charts. Their open embeddings transport the already verified actual
source stalk domains, then Γ(Spec C) identifies the same chart ring. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open W4Universal UniversalResidual
open GenericDoubleRoot Weyl Singular
open HROriginalRawFiveGenerators HROriginalKMRawAllExactPullbacks
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawFrameCompletedAtlas
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMReducedStructureSheaf HROriginalKMArcSmoothCharts HROriginalKMCompletedNoetherianInput
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private theorem actualSpecReduced_of_stalkDomains (R : CommRingCat.{u})
    (h : ∀ x : Spec R, IsDomain ((Spec R).presheaf.stalk x)) : IsReduced R := by
  letI : IsReduced Γ(Spec R, ⊤) := schemeSections_reduced_of_stalkDomains (Spec R) h ⊤
  let e : R ≃+* Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  refine ⟨fun a ha => e.injective ?_⟩
  exact (ha.map e.toRingHom).eq_zero.trans (map_zero e).symm

theorem publishedCompletedRaw_reduced_of_source_stalkDomains
    (h : ∀ x : publishedIndependentCompleted K c i hi,
      IsDomain ((publishedIndependentCompleted K c i hi).presheaf.stalk x))
    (a : OriginalPublishedFrameIndex) : IsReduced (originalCompletedFiveChartRing K c i hi a) := by
  let R := CommRingCat.of (originalCompletedFiveChartRing K c i hi a)
  let f : Spec R ⟶ publishedIndependentCompleted K c i hi := publishedRawFrameCompletedIncl K c i hi a
  letI : IsOpenImmersion f := publishedRawFrameCompletedIncl_open K c i hi a
  have hS (x : Spec R) : IsDomain ((Spec R).presheaf.stalk x) := by
    letI := h (f.base x)
    let e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
    exact e.symm.injective.isDomain e.symm.toRingHom
  exact actualSpecReduced_of_stalkDomains R hS

theorem publishedCompletedRaw_reduced_of_namedInputs
    (disk : FormalDiskRegular_032C_0AFS.{u}) (poly : TwoPolynomialChartsRegular_00T7_07NF.{u})
    (tag0316 : AdicCompletionNoetherian0316.{u}) (tag07PX : G_Ring_07PX.{u})
    (tag0AH2 : RegularCompletion_0AH2.{u}) (tag07C1 : RegularBaseChange_07C1.{u})
    (tag0H7S : RegularAscends_0H7S.{u}) (tag00NP : RegularLocalDomain_00NP.{u})
    (a : OriginalPublishedFrameIndex) : IsReduced (originalCompletedFiveChartRing K c i hi a) :=
  publishedCompletedRaw_reduced_of_source_stalkDomains K c i hi
    (publishedIndependentCompleted_stalkDomain_of_namedInputs K c i hi disk poly
      tag0316 tag07PX tag0AH2 tag07C1 tag0H7S tag00NP) a

#print axioms publishedCompletedRaw_reduced_of_source_stalkDomains
#print axioms publishedCompletedRaw_reduced_of_namedInputs
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
