import HROriginalKMClosedFibreFiniteIntersectionRange
import HROriginalKMNativeOpenIsoOfRange
import Mathlib.AlgebraicGeometry.Restrict

/-! Every nonempty finite intersection of the literal six opens
of the original scheme fibre is an affine open *as a scheme*.
These are the affine-cover hypotheses in Stacks 01XD. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
open HROriginalKMOriginalFieldFibrePairs HROriginalKMPrincipalRingScheme HROriginalKMSixArcPairPrincipal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeOpenIsoOfRange
universe u

private theorem mem_finsetInfSchemeOpen {X : Scheme.{u}} {J : Type} (U : J → X.Opens)
    (I : Finset J) (x : X) : x ∈ I.inf U ↔ ∀ j ∈ I, x ∈ U j := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.inf_insert]
    change (x ∈ U a ∧ x ∈ I.inf U) ↔ ∀ j ∈ (Insert.insert a I : Finset J), x ∈ U j
    rw [ih]
    constructor
    · rintro ⟨ha',hI⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ha'
      · exact hI j hj
    · intro h
      exact ⟨h a (Finset.mem_insert_self a I),fun j hj => h j (Finset.mem_insert_of_mem hj)⟩

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualClosedFiniteInterRing (a : Option (Fin 5)) :
    CommRing (originalSixFieldWhole K c i hi (residue c) a) :=
  originalChartFieldFibreCommRing c (originalSixSurfaceWhole K a) i hi (residue c)

local instance publishedClosedChart_openForFinite (b : Option (Fin 5)) :
    IsOpenImmersion (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b) :=
  publishedCompletedNamedFibreChart_open K c i hi (residue c) b
local instance publishedClosedFiniteIncl_openForFinite (a : Option (Fin 5)) (I : Finset (Option (Fin 5))) :
    IsOpenImmersion (publishedClosedFiniteIntersectionIncl K c i hi a I) :=
  publishedClosedFiniteIntersectionIncl_open K c i hi a I

def publishedClosedFibreFiniteOpen (I : Finset (Option (Fin 5))) :
    (publishedCompletedFieldFibre K c i hi (residue c)).Opens :=
  I.inf (fun b => (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).opensRange)

private theorem publishedClosedFiniteOpen_range (I : Finset (Option (Fin 5))) :
    Set.range (publishedClosedFibreFiniteOpen K c i hi I).ι.base =
      {x | ∀ b ∈ I, x ∈ Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base} := by
  let U := publishedClosedFibreFiniteOpen K c i hi I
  have hmem (x : publishedCompletedFieldFibre K c i hi (residue c)) :
      x ∈ U ↔ ∀ b ∈ I, x ∈ Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).base :=
    mem_finsetInfSchemeOpen (fun b => (publishedCompletedNamedFibreChartIncl K c i hi (residue c) b).opensRange) I x
  change Set.range U.ι.base = _
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    rw [Scheme.Opens.ι_base_apply]
    exact (hmem y.val).mp y.prop
  · intro hx
    exact ⟨⟨x,(hmem x).mpr hx⟩,rfl⟩

private theorem publishedClosedFiniteOpen_sameRange (I : Finset (Option (Fin 5)))
    (a : Option (Fin 5)) (ha : a ∈ I) :
    Set.range (publishedClosedFiniteIntersectionIncl K c i hi a I).base =
      Set.range (publishedClosedFibreFiniteOpen K c i hi I).ι.base :=
  (publishedClosedFiniteIntersectionIncl_range K c i hi a I ha).trans
    (publishedClosedFiniteOpen_range K c i hi I).symm

def publishedClosedFibreFiniteOpenIso (I : Finset (Option (Fin 5))) (a : Option (Fin 5)) (ha : a ∈ I) :
    Spec (CommRingCat.of (Localization.Away (publishedClosedFiniteIntersectionDen K c i hi a I))) ≅
      (publishedClosedFibreFiniteOpen K c i hi I : Scheme.{u}) :=
  nativeOpenIsoOfRange _ _ (publishedClosedFiniteOpen_sameRange K c i hi I a ha)

theorem publishedClosedFibreFiniteOpenIso_reads (I : Finset (Option (Fin 5))) (a : Option (Fin 5)) (ha : a ∈ I) :
    (publishedClosedFibreFiniteOpenIso K c i hi I a ha).hom ≫
      (publishedClosedFibreFiniteOpen K c i hi I).ι = publishedClosedFiniteIntersectionIncl K c i hi a I :=
  nativeOpenIsoOfRange_hom _ _ (publishedClosedFiniteOpen_sameRange K c i hi I a ha)

theorem publishedClosedFibreFiniteOpen_affine (I : Finset (Option (Fin 5))) (hI : I.Nonempty) :
    ∃ R : CommRingCat.{u},
      Nonempty (Spec R ≅ (publishedClosedFibreFiniteOpen K c i hi I : Scheme.{u})) := by
  obtain ⟨a,ha⟩ := hI
  exact ⟨_,⟨publishedClosedFibreFiniteOpenIso K c i hi I a ha⟩⟩

#print axioms publishedClosedFibreFiniteOpenIso_reads
#print axioms publishedClosedFibreFiniteOpen_affine
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
