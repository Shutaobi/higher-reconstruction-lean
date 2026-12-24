import HigherReconstruction.PaperJoins.Sec081ActualCentralTwoPrincipalWitnessesFromOriginalFullSections
import D5ActualContractionPrincipalPushFromActualAffineCut
import D5ActualPublishedCentralCechHZero
import D5ActualFiniteGlobalSectionsFromAugmentation
import D5ActualCompletedNoetherianInput0316
import HigherReconstruction.HKDepth
import HigherReconstruction.D5GeoPush
import HigherReconstruction.HDModel

/-! The natural global-section action of the actual central bundle over its
actual affine D5 target is an isomorphism: finite presentation through the
actual free column, the literal principal inverse opens from the original
scheme, and the actual two regular parameters of the central quotient.
No arbitrary McKay End comparison or global trivialization. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedCentralCut HROriginalChartCentralCut
open HROriginalCompletedCentralCutsFaces HROriginalKMSixArcPairPrincipal
open HROriginalKMCompletedNoetherianInput
open Moment.Transfer.GeometryMap.Reduction
universe u
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 230000

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i^2=-1)
local notation "R" => centralRing K
local notation "π" => publishedCompletedCentralSurface_toCentral K c i hi
local notation "a" => nativeD5PublishedCentralGamma K c i hi

theorem originalActualCentralRegularPairAtSameTime81 :
    RegularPair ((timeMap c).q (Local.dy c)) ((timeMap c).q (Local.dz c)) := by
  have q := central_pair c
  exact ⟨q.first,by
    rintro z ⟨w,e⟩
    obtain ⟨v,hv⟩ := q.second z w e
    exact ⟨v,hv.symm⟩⟩

theorem nativeD5PublishedCentralEndPushLocalizedOfOwnPrincipal81
    (V : (publishedCompletedCentralSurface K c i hi).Modules)
    (point : ∀ s,NativeActualTPointwiseSplit V (nativeD5PublishedCentralOrderedAtlas K c i hi s))
    (e : R) (w : NativeActualContractionPrincipalWitness π e)
    (fp : letI := nativeActualGlobalSectionBaseModule a V
      Module.FinitePresentation R (NativeActualGlobalSections V)) :
    letI := nativeActualGlobalEndBaseAlgebra a V
    letI := nativeActualGlobalSectionBaseModule a V
    Function.Bijective (RegularPair.localized e (nativeActualGlobalEndPush a V).toLinearMap) := by
  letI : IsOpenImmersion w.j := w.immersion
  let A (s : Fin 6) := nativeD5PublishedCentralChartObject K c i hi s
  let k (s : Fin 6) : Spec (A s) ⟶ publishedCompletedCentralSurface K c i hi := nativeD5PublishedCentralChartIncl K c i hi s
  letI : ∀ s,IsOpenImmersion (k s) := fun s => nativeD5PublishedCentralChartIncl_open K c i hi s
  let b (s : Fin 6) : CommRingCat.of R ⟶ A s :=
    CommRingCat.ofHom (originalCompletedCentralChartScalar c (originalSixSurfaceWhole K (nativeD5SixChartIndex s)) i hi)
  have reads (s : Fin 6) : k s ≫ π = Spec.map (b s) :=
    publishedCompletedCentralCutChartIncl_reads_central K c i hi (nativeD5SixChartIndex s)
  exact nativeActualContractionEndPush_bijective_of_affine_principal_cut π V e A k
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    b reads (nativeD5PublishedCentralPairDen K c i hi)
    (nativeD5PublishedCentralOrderedPair_preimage K c i hi) point w.j w.range w.scalar fp

theorem originalActualCentralGammaEndBijectiveFromOwnEndReflexive81
    (tag0316 : AdicCompletionNoetherian0316.{u})
    (V : (publishedCompletedCentralSurface K c i hi).Modules)
    (point : ∀ s,NativeActualTPointwiseSplit V (nativeD5PublishedCentralOrderedAtlas K c i hi s))
    (j : nativeStructureModule (publishedCompletedCentralSurface K c i hi) ⟶ V) (p : V ⟶ nativeStructureModule (publishedCompletedCentralSurface K c i hi))
    (split : j ≫ p = 𝟙 _)
    (finiteEnd : letI := nativeActualGlobalEndBaseAlgebra a V; Module.Finite R (End V))
    (refl : letI := nativeActualGlobalEndBaseAlgebra a V; Module.IsReflexive R (End V)) :
    Function.Bijective (nativeActualGlobalEndPush a V) := by
  letI : IsNoetherianRing (Local.BaseRing c) := actualD5CompletedTarget_noetherian_of_tag0316 c tag0316
  letI : IsNoetherianRing R := isNoetherianRing_of_surjective
    (Local.BaseRing c) R (timeMap c).q (timeMap c).onto
  letI : Algebra R (End V) := nativeActualGlobalEndBaseAlgebra a V
  letI : Module R (NativeActualGlobalSections V) := nativeActualGlobalSectionBaseModule a V
  letI : Module.IsReflexive R (End V) := refl
  letI : Module.Finite R (NativeActualGlobalSections V) :=
    nativeActualGlobalSections_finite_of_original_split a j p split finiteEnd
  have fp : Module.FinitePresentation R (NativeActualGlobalSections V) :=
    Module.finitePresentation_of_finite R (NativeActualGlobalSections V)
  let y := Classical.choice (originalActualCentralDyPrincipalWitness81 K c i hi)
  let z := Classical.choice (originalActualCentralDzPrincipalWitness81 K c i hi)
  have readY := nativeD5PublishedCentralEndPushLocalizedOfOwnPrincipal81 K c i hi V point _ y fp
  have readZ := nativeD5PublishedCentralEndPushLocalizedOfOwnPrincipal81 K c i hi V point _ z fp
  exact (originalActualCentralRegularPairAtSameTime81 K c).push_bijective
    (nativeActualOriginalGlobalSectionColumn a p)
    (nativeActualOriginalGlobalSectionColumn_injective a p j split)
    (nativeActualGlobalEndPush a V) readY readZ.2

#print axioms originalActualCentralRegularPairAtSameTime81
#print axioms nativeD5PublishedCentralEndPushLocalizedOfOwnPrincipal81
#print axioms originalActualCentralGammaEndBijectiveFromOwnEndReflexive81
end HigherReconstruction.D5ActualAffine
end
