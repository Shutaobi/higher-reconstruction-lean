import D5ActualPublishedClosedFibreWindowMatrixEnd

/-! A literal scalar column and row between the actual meet structure
sheaf and its actual finite free product. Nothing identifies the
extending summand with a preferred free coordinate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1) (I : Finset (Option (Fin 5))) (n : ℕ)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Bκ" => NativeD5OriginalKappaFibreWindowRing K c i hi I
local notation "Oκ" => nativeStructureModule Xκ
local notation "Cκ" => nativeActualMeetCoefficientSheaf Wκ Oκ
local notation "Fκ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n
local notation "Pκ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n
local notation "σκ" => nativeActualMeetEndOpenScalarRingHom Wκ Oκ

def nativeD5OriginalKappaWindowScalarColumn (v : Fin n → Bκ) : Cκ ⟶ Pκ :=
  Limits.Pi.lift (fun k => σκ (v k))

theorem nativeD5OriginalKappaWindowScalarColumn_reads (v : Fin n → Bκ) (j : Fin n) :
    nativeD5OriginalKappaWindowScalarColumn K c i hi I n v ≫ Limits.Pi.π Fκ j = σκ (v j) :=
  Limits.Pi.lift_π (fun k => σκ (v k)) j

def nativeD5OriginalKappaWindowScalarRow (v : Fin n → Bκ) : Pκ ⟶ Cκ :=
  ∑ k : Fin n, Limits.Pi.π Fκ k ≫ σκ (v k)

#print axioms nativeD5OriginalKappaWindowScalarColumn
#print axioms nativeD5OriginalKappaWindowScalarColumn_reads
#print axioms nativeD5OriginalKappaWindowScalarRow
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
