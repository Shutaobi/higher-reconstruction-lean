import HigherReconstruction.D5GeoAdicClosed
import HigherReconstruction.D5GeoGeneralSection
import HigherReconstruction.D5GeoSupport
import HigherReconstruction.D5GeoNormal
import HigherReconstruction.D5GeoJetDetection
import HROriginalKMActualD5CompletedTargetDimension
import HROriginalKMActualCompletedTargetNormal
import HROriginalKMPublishedCompletedSourceRegular
import HROriginalKMPublishedCompletedResidueFibreDimension
import HROriginalKMPublishedCompletedBirationalOpen
import HROriginalKMClosedFibreActualComponentIncidence

/-! Independently expose the already constructed geometric part of original
8.1 on its literal completed contraction and base. The target is
Local.BaseRing c (not arbitrary isomorphic R); the source and morphism are
publishedIndependentCompleted / its contraction. This packet deliberately
does not assert the remaining projectivity/reduced-component/crepancy pieces:
they have separate certificate producers. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
open GenericDoubleRoot Singular Chart
open HROriginalPublishedIndependentCompleted HROriginalPublishedCompletedSixAtlas
open HROriginalKMCompletedNoetherianInput HROriginalKMArcSmoothCharts
open HROriginalPublishedNamedFibre HROriginalKMOpenCoverDimension Height
open HROriginalCompletedOffSectionIso HROriginalPublishedOffDensity
open HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K]

/-- Only independent ordinary statements on formal disks, polynomial rings,
completion, hypersurfaces and Serre's criterion. No conclusion about X_c or
R_c is a field. The dimension premise is for every field, before c. -/
structure Original81NamedElementaryGeometryInputs where
  disk : FormalDiskRegular_032C_0AFS.{u}
  poly : TwoPolynomialChartsRegular_00T7_07NF.{u}
  tag0316 : AdicCompletionNoetherian0316.{u}
  tag07PX : G_Ring_07PX.{u}
  tag0AH2 : RegularCompletion_0AH2.{u}
  tag07C1 : RegularBaseChange_07C1.{u}
  tag0H7S : RegularAscends_0H7S.{u}
  tag032C : D5FormalDiskDimension_032C.{u}
  tag00KW : NonzeroPrincipalDimensionDrop_00KW.{u}
  regular : Height.RegularParameter K
  cm : Height.HypersurfaceCM K
  serre : Height.Serre (S K)
  bgm : Surface.BGM K
  closed : Surface.Closed K
  fibreDim : ∀ (F : Type u) [Field F], Height.ActualPolynomialFibreDimensionTwo F

variable (c i : K) (hi : i ^ 2 = -1)

/-- Partial geometry certificate with explicit named assertions. These data
are sufficient for target, regularity, fibre bound, birational open, and
closed-point node incidence; not a replacement for the full D5 geometry. -/
structure ActualOriginal81ElementaryGeometry : Prop where
  complete : IsAdicComplete (Affine.maximal c) (Local.BaseRing c)
  dimension : KrullDimensionExactly (Local.BaseRing c) 3
  normal : Height.Normal (Local.BaseRing c)
  sectionD5 : ∀ (r a b d : K), r ≠ 0 →
    Nonempty (Surface.PlaneQuot r a b d (H_c c) ≃ₐ[K]
      Surface.SurfaceQuot (Surface.surf : Ring3 K))
  regular : ∀ x : publishedIndependentCompleted K c i hi,
    SchemeRegularStalkAt (publishedIndependentCompleted K c i hi) x
  fibreBound : ∀ x : PrimeSpectrum (Local.BaseRing c),
    NoTwoStrictSpecializations (publishedCompletedResidueFibre K c i hi x)
  denseIso : Dense (originalCompletedOffSectionOpen c).1 ∧
    Dense ((publishedIndependentCompletedContraction K c i hi).base ⁻¹'
      (originalCompletedOffSectionOpen c).1) ∧
    IsIso ((publishedIndependentCompletedContraction K c i hi) ∣_ originalCompletedOffSectionOpen c)
  reducedJacobian :
    (Section.relative c).radical = RingHom.ker (singSection c) ∧
    (Section.absolute c).radical = RingHom.ker (singSection c)
  reducedJacobianRead : ∀ f : S K,
    (Section.reducedAbsolute c) ((Ideal.Quotient.mk (Section.absolute c).radical) f) =
      singSection c f
  markedNodeIncidence : ∀ j : Fin 4,
    closedVActualNodeTail K j ≫ closedVActualComponent K c i hi (closedVReducedTreeTail j) =
    closedVActualNodeHead K j ≫ closedVActualComponent K c i hi (closedVReducedTreeHead j)

theorem actualOriginal81ElementaryGeometry_from_named
    (h : Original81NamedElementaryGeometryInputs K) :
    ActualOriginal81ElementaryGeometry K c i hi := by
  refine ⟨Affine.complete_germ c,
    actualD5CompletedTarget_dimension_three K c h.tag0316 h.tag032C h.tag00KW,
    actualD5CompletedTarget_normal_of_namedInputs K c h.tag0316 h.regular h.cm h.serre,
    ?_, ?_, ?_, originalPublishedCompleted_offSection_dense_iso K c i hi,
    Section.common_radical c, Section.reducedAbsolute_mk c,
    closedVActualNodeIncidence K c i hi⟩
  · intro r a b d hr
    exact Surface.general_section r a b d h.bgm h.closed hr c
  · exact publishedIndependentCompleted_regularAt_every_point K c i hi
      h.disk h.poly h.tag0316 h.tag07PX h.tag0AH2 h.tag07C1 h.tag0H7S
  · intro x
    exact publishedCompletedResidueFibre_noTwo K c i hi x
      (h.fibreDim (OriginalCompletedResidueField c x))

/-- All original parameters, even equal ones. Literal completed-ring iso,
intrinsic vertex 22-jet iso, arbitrary ambient contact mod m^23, and
formal-contact obstruction; these are independent of the categorical inputs. -/
theorem actualOriginal81ContactOfAllParameters (c d : K) :
    Jets22.Detection c d := Jets22.detect c d

theorem actualOriginal81DistinctContactOfDistinctParameters (c d : K) (ne : c ≠ d) :
    IsEmpty (Local.BaseRing c ≃ₐ[K] Local.BaseRing d) ∧
    IsEmpty (Jets22.Germ c ≃ₐ[K] Jets22.Germ d) ∧
    ¬ Jets22.Contact c d ∧ ¬ Jets22.FormalContact c d :=
  (actualOriginal81ContactOfAllParameters K c d).separate ne

#print axioms actualOriginal81ElementaryGeometry_from_named
#print axioms actualOriginal81ContactOfAllParameters
#print axioms actualOriginal81DistinctContactOfDistinctParameters
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
