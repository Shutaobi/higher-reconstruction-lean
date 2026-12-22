import HROriginalKMClosedFibreStructureCechRead
import HROriginalKMStructureCechSigns

/-! The signed structure-sheaf Čech differentials on the actual
finite cover and their actual coordinate reads in degrees 0–2. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
open HROriginalKMOriginalFieldFibrePairs HROriginalKMSixArcPairPrincipal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineSpecRead
open HigherReconstruction.HROriginalKMStructureCechSigns
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local notation "Fκ" => publishedCompletedFieldFibre K c i hi (residue c)
local instance structuralDChartOpen (a : Option (Fin 5)) :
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

local instance structuralDPairOpen (a b : Option (Fin 5)) :
    IsOpenImmersion (closedStructureCechPairIncl K c i hi a b) :=
  (publishedClosedFibreCechTriangle K c i hi a b a).overAB_open
local instance structuralDTripleOpen (a b d : Option (Fin 5)) :
    IsOpenImmersion (closedStructureCechTripleIncl K c i hi a b d) :=
  (publishedClosedFibreCechTriangle K c i hi a b d).overTriple_open
local instance structuralDPairRing (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

abbrev closedStructuralChartSections (a : Option (Fin 5)) : CommRingCat.{u} :=
  Γ(Fκ, (closedStructureCechIncl K c i hi a).opensRange)
abbrev closedStructuralPairSections (a b : Option (Fin 5)) : CommRingCat.{u} :=
  Γ(Fκ, (closedStructureCechPairIncl K c i hi a b).opensRange)
abbrev closedStructuralTripleSections (a b d : Option (Fin 5)) : CommRingCat.{u} :=
  Γ(Fκ, (closedStructureCechTripleIncl K c i hi a b d).opensRange)

def closedStructureCech_d0 (a b : Option (Fin 5))
    (x : closedStructuralChartSections K c i hi a) (y : closedStructuralChartSections K c i hi b) :
    closedStructuralPairSections K c i hi a b :=
  (closedStructureCechPairSndRes K c i hi a b).hom y - (closedStructureCechPairFstRes K c i hi a b).hom x

theorem closedStructureCech_d0_read (a b : Option (Fin 5))
    (x : closedStructuralChartSections K c i hi a) (y : closedStructuralChartSections K c i hi b) :
    (closedStructureCechPairIso K c i hi a b).hom.hom (closedStructureCech_d0 K c i hi a b x y) =
      originalSixFieldPairSnd K c i hi (residue c) a b ((closedStructureCechChartIso K c i hi b).hom.hom y) -
      originalSixFieldPairFst K c i hi (residue c) a b ((closedStructureCechChartIso K c i hi a).hom.hom x) :=
  structuralCech_signed_d0 (closedStructureCechChartIso K c i hi a).hom
    (closedStructureCechChartIso K c i hi b).hom (closedStructureCechPairIso K c i hi a b).hom
    (closedStructureCechPairFstRes K c i hi a b) (closedStructureCechPairSndRes K c i hi a b)
    (CommRingCat.ofHom (originalSixFieldPairFst K c i hi (residue c) a b))
    (CommRingCat.ofHom (originalSixFieldPairSnd K c i hi (residue c) a b))
    (closedStructureCechPairFstRes_read K c i hi a b) (closedStructureCechPairSndRes_read K c i hi a b) x y

def closedStructureCech_d1 (a b d : Option (Fin 5))
    (x : closedStructuralPairSections K c i hi a b) (y : closedStructuralPairSections K c i hi a d)
    (z : closedStructuralPairSections K c i hi b d) : closedStructuralTripleSections K c i hi a b d :=
  (closedStructureCechTripleBDRes K c i hi a b d).hom z -
    (closedStructureCechTripleADRes K c i hi a b d).hom y + (closedStructureCechTripleABRes K c i hi a b d).hom x

theorem closedStructureCech_d1_read (a b d : Option (Fin 5))
    (x : closedStructuralPairSections K c i hi a b) (y : closedStructuralPairSections K c i hi a d)
    (z : closedStructuralPairSections K c i hi b d) :
    (closedStructureCechTripleIso K c i hi a b d).hom.hom (closedStructureCech_d1 K c i hi a b d x y z) =
      (nativeSpecMapRead (publishedClosedFibreCechTriangle K c i hi a b d).toBD).hom
        ((closedStructureCechPairIso K c i hi b d).hom.hom z) -
      (nativeSpecMapRead (publishedClosedFibreCechTriangle K c i hi a b d).toAD).hom
        ((closedStructureCechPairIso K c i hi a d).hom.hom y) +
      (nativeSpecMapRead (publishedClosedFibreCechTriangle K c i hi a b d).toAB).hom
        ((closedStructureCechPairIso K c i hi a b).hom.hom x) :=
  structuralCech_signed_d1 (closedStructureCechPairIso K c i hi a b).hom
    (closedStructureCechPairIso K c i hi a d).hom (closedStructureCechPairIso K c i hi b d).hom
    (closedStructureCechTripleIso K c i hi a b d).hom
    (closedStructureCechTripleABRes K c i hi a b d) (closedStructureCechTripleADRes K c i hi a b d)
    (closedStructureCechTripleBDRes K c i hi a b d)
    (nativeSpecMapRead (publishedClosedFibreCechTriangle K c i hi a b d).toAB)
    (nativeSpecMapRead (publishedClosedFibreCechTriangle K c i hi a b d).toAD)
    (nativeSpecMapRead (publishedClosedFibreCechTriangle K c i hi a b d).toBD)
    (closedStructureCechTripleABRes_read K c i hi a b d) (closedStructureCechTripleADRes_read K c i hi a b d)
    (closedStructureCechTripleBDRes_read K c i hi a b d) x y z

theorem closedStructureCech_d1_zero_implies_nativeTriple (a b d : Option (Fin 5))
    (x : closedStructuralPairSections K c i hi a b) (y : closedStructuralPairSections K c i hi a d)
    (z : closedStructuralPairSections K c i hi b d) (h : closedStructureCech_d1 K c i hi a b d x y z = 0) :
    (publishedClosedFibreCechTriangle K c i hi a b d).NativeTripleEquation
      ((closedStructureCechPairIso K c i hi a b).hom.hom x)
      ((closedStructureCechPairIso K c i hi b d).hom.hom z)
      ((closedStructureCechPairIso K c i hi a d).hom.hom y) := by
  let T := publishedClosedFibreCechTriangle K c i hi a b d
  let A := (nativeSpecMapRead T.toAB).hom ((closedStructureCechPairIso K c i hi a b).hom.hom x)
  let B := (nativeSpecMapRead T.toBD).hom ((closedStructureCechPairIso K c i hi b d).hom.hom z)
  let D := (nativeSpecMapRead T.toAD).hom ((closedStructureCechPairIso K c i hi a d).hom.hom y)
  have hh := closedStructureCech_d1_read K c i hi a b d x y z
  rw [h,map_zero] at hh
  have e : B-D+A = 0 := hh.symm
  change A+B=D
  rw [show B-D+A = A+B-D by ring,sub_eq_zero] at e
  exact e

#print axioms closedStructureCech_d0_read
#print axioms closedStructureCech_d1_read
#print axioms closedStructureCech_d1_zero_implies_nativeTriple
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
