import HROriginalKMClosedFibreStructuralCechRecognition

/-! The actual structure sections on the ordered chart, pair and
triple opens, with natural isomorphisms to the corresponding
coordinate rings on the same original closed fibre. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
open HROriginalKMOriginalFieldFibrePairs HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineOpenStructureSections
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineSpecRead
universe u

def structuralFaceRestriction {X : Scheme.{u}} {R S : CommRingCat.{u}}
    {j : Spec R ⟶ X} {k : Spec S ⟶ X} [IsOpenImmersion j] [IsOpenImmersion k]
    {f : Spec S ⟶ Spec R} (h : StructureFaceRead j k f) :
    Γ(X, j.opensRange) ⟶ Γ(X, k.opensRange) :=
  X.presheaf.map (homOfLE h.choose).op

theorem structuralFaceRestriction_read {X : Scheme.{u}} {R S : CommRingCat.{u}}
    {j : Spec R ⟶ X} {k : Spec S ⟶ X} [IsOpenImmersion j] [IsOpenImmersion k]
    {f : Spec S ⟶ Spec R} (h : StructureFaceRead j k f) :
    structuralFaceRestriction h ≫ (nativeAffineImmersionSectionsIso k).hom =
      (nativeAffineImmersionSectionsIso j).hom ≫ nativeSpecMapRead f :=
  h.choose_spec

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev closedStructureCechIncl (a : Option (Fin 5)) :=
  publishedCompletedNamedFibreChartIncl K c i hi (residue c) a
abbrev closedStructureCechPairIncl (a b : Option (Fin 5)) :=
  (publishedClosedFibreCechTriangle K c i hi a b a).overAB
abbrev closedStructureCechTripleIncl (a b d : Option (Fin 5)) :=
  (publishedClosedFibreCechTriangle K c i hi a b d).overTriple

local instance closedStructureCechChart_open (a : Option (Fin 5)) :
    IsOpenImmersion (closedStructureCechIncl K c i hi a) :=
  publishedCompletedNamedFibreChart_open K c i hi (residue c) a


local instance closedStructExactOpenA (a b d : Option (Fin 5)) :
    IsOpenImmersion (publishedClosedFibreCechTriangle K c i hi a b d).iA :=
  publishedCompletedNamedFibreChart_open K c i hi (residue c) a

local instance closedStructExactOpenB (a b d : Option (Fin 5)) :
    IsOpenImmersion (publishedClosedFibreCechTriangle K c i hi a b d).iB :=
  publishedCompletedNamedFibreChart_open K c i hi (residue c) b

local instance closedStructExactOpenD (a b d : Option (Fin 5)) :
    IsOpenImmersion (publishedClosedFibreCechTriangle K c i hi a b d).iD :=
  publishedCompletedNamedFibreChart_open K c i hi (residue c) d

local instance closedStructExactOpenAB (a b d : Option (Fin 5)) :
    IsOpenImmersion (publishedClosedFibreCechTriangle K c i hi a b d).overAB :=
  (publishedClosedFibreCechTriangle K c i hi a b d).overAB_open

local instance closedStructExactOpenAD (a b d : Option (Fin 5)) :
    IsOpenImmersion (publishedClosedFibreCechTriangle K c i hi a b d).overAD :=
  (publishedClosedFibreCechTriangle K c i hi a b d).overAD_open

local instance closedStructExactOpenBD (a b d : Option (Fin 5)) :
    IsOpenImmersion (publishedClosedFibreCechTriangle K c i hi a b d).overBD :=
  (publishedClosedFibreCechTriangle K c i hi a b d).overBD_open

local instance closedStructExactOpenTriple (a b d : Option (Fin 5)) :
    IsOpenImmersion (publishedClosedFibreCechTriangle K c i hi a b d).overTriple :=
  (publishedClosedFibreCechTriangle K c i hi a b d).overTriple_open

local instance closedStructureCechPair_open (a b : Option (Fin 5)) :
    IsOpenImmersion (closedStructureCechPairIncl K c i hi a b) :=
  (publishedClosedFibreCechTriangle K c i hi a b a).overAB_open
local instance closedStructureCechTriple_open (a b d : Option (Fin 5)) :
    IsOpenImmersion (closedStructureCechTripleIncl K c i hi a b d) :=
  (publishedClosedFibreCechTriangle K c i hi a b d).overTriple_open

def closedStructureCechChartIso (a : Option (Fin 5)) :=
  nativeAffineImmersionSectionsIso (closedStructureCechIncl K c i hi a)
def closedStructureCechPairIso (a b : Option (Fin 5)) :=
  nativeAffineImmersionSectionsIso (closedStructureCechPairIncl K c i hi a b)
def closedStructureCechTripleIso (a b d : Option (Fin 5)) :=
  nativeAffineImmersionSectionsIso (closedStructureCechTripleIncl K c i hi a b d)

abbrev closedStructureCechPairFstRes (a b : Option (Fin 5)) :=
  structuralFaceRestriction (publishedClosedFibreStructuralCechRecognition K c i hi a b a).pairFst
abbrev closedStructureCechPairSndRes (a b : Option (Fin 5)) :=
  structuralFaceRestriction (publishedClosedFibreStructuralCechRecognition K c i hi a b a).pairSnd
abbrev closedStructureCechTripleABRes (a b d : Option (Fin 5)) :=
  structuralFaceRestriction (publishedClosedFibreStructuralCechRecognition K c i hi a b d).tripleAB
abbrev closedStructureCechTripleADRes (a b d : Option (Fin 5)) :=
  structuralFaceRestriction (publishedClosedFibreStructuralCechRecognition K c i hi a b d).tripleAD
abbrev closedStructureCechTripleBDRes (a b d : Option (Fin 5)) :=
  structuralFaceRestriction (publishedClosedFibreStructuralCechRecognition K c i hi a b d).tripleBD

theorem closedStructureCechPairFstRes_read (a b : Option (Fin 5)) :
    closedStructureCechPairFstRes K c i hi a b ≫ (closedStructureCechPairIso K c i hi a b).hom =
      (closedStructureCechChartIso K c i hi a).hom ≫
        CommRingCat.ofHom (originalSixFieldPairFst K c i hi (residue c) a b) := by
  have h := structuralFaceRestriction_read (publishedClosedFibreStructuralCechRecognition K c i hi a b a).pairFst
  change _ = _ ≫ nativeSpecMapRead (Spec.map (CommRingCat.ofHom (originalSixFieldPairFst K c i hi (residue c) a b))) at h
  rw [nativeSpecMapRead_specMap] at h
  exact h

theorem closedStructureCechPairSndRes_read (a b : Option (Fin 5)) :
    closedStructureCechPairSndRes K c i hi a b ≫ (closedStructureCechPairIso K c i hi a b).hom =
      (closedStructureCechChartIso K c i hi b).hom ≫
        CommRingCat.ofHom (originalSixFieldPairSnd K c i hi (residue c) a b) := by
  have h := structuralFaceRestriction_read (publishedClosedFibreStructuralCechRecognition K c i hi a b a).pairSnd
  change _ = _ ≫ nativeSpecMapRead (Spec.map (CommRingCat.ofHom (originalSixFieldPairSnd K c i hi (residue c) a b))) at h
  rw [nativeSpecMapRead_specMap] at h
  exact h

theorem closedStructureCechTripleABRes_read (a b d : Option (Fin 5)) :
    closedStructureCechTripleABRes K c i hi a b d ≫ (closedStructureCechTripleIso K c i hi a b d).hom =
      (closedStructureCechPairIso K c i hi a b).hom ≫
        nativeSpecMapRead (publishedClosedFibreCechTriangle K c i hi a b d).toAB :=
  structuralFaceRestriction_read (publishedClosedFibreStructuralCechRecognition K c i hi a b d).tripleAB

theorem closedStructureCechTripleADRes_read (a b d : Option (Fin 5)) :
    closedStructureCechTripleADRes K c i hi a b d ≫ (closedStructureCechTripleIso K c i hi a b d).hom =
      (closedStructureCechPairIso K c i hi a d).hom ≫
        nativeSpecMapRead (publishedClosedFibreCechTriangle K c i hi a b d).toAD :=
  structuralFaceRestriction_read (publishedClosedFibreStructuralCechRecognition K c i hi a b d).tripleAD

theorem closedStructureCechTripleBDRes_read (a b d : Option (Fin 5)) :
    closedStructureCechTripleBDRes K c i hi a b d ≫ (closedStructureCechTripleIso K c i hi a b d).hom =
      (closedStructureCechPairIso K c i hi b d).hom ≫
        nativeSpecMapRead (publishedClosedFibreCechTriangle K c i hi a b d).toBD :=
  structuralFaceRestriction_read (publishedClosedFibreStructuralCechRecognition K c i hi a b d).tripleBD

#print axioms closedStructureCechPairFstRes_read
#print axioms closedStructureCechPairSndRes_read
#print axioms closedStructureCechTripleABRes_read
#print axioms closedStructureCechTripleADRes_read
#print axioms closedStructureCechTripleBDRes_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
