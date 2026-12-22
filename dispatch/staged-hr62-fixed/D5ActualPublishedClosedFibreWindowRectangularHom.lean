import D5ActualPublishedClosedFibreWindowMatrixEnd

/-! Rectangular matrices act between the two actual free meet products
on the very same fibre window. Unlike the square projector this
allows the two independently chosen original coordinate ranks. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1) (I : Finset (Option (Fin 5)))

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Bκ" => NativeD5OriginalKappaFibreWindowRing K c i hi I
local notation "Cκ" => nativeActualMeetCoefficientSheaf Wκ (nativeStructureModule Xκ)
local notation "Fκ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I
local notation "Pκ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I

def nativeD5OriginalKappaWindowRectangularRow {m n : ℕ}
    (E : Fin m → Fin n → Bκ) (j : Fin m) : Pκ n ⟶ Cκ :=
  ∑ k : Fin n, Limits.Pi.π (Fκ n) k ≫
    nativeActualMeetEndOpenScalarRingHom Wκ (nativeStructureModule Xκ) (E j k)

def nativeD5OriginalKappaWindowRectangularHom {m n : ℕ}
    (E : Fin m → Fin n → Bκ) : Pκ n ⟶ Pκ m :=
  Limits.Pi.lift (nativeD5OriginalKappaWindowRectangularRow K c i hi I E)

theorem nativeD5OriginalKappaWindowRectangularHom_reads {m n : ℕ}
    (E : Fin m → Fin n → Bκ) (j : Fin m) :
    nativeD5OriginalKappaWindowRectangularHom K c i hi I E ≫ Limits.Pi.π (Fκ m) j =
      ∑ k : Fin n, Limits.Pi.π (Fκ n) k ≫
        nativeActualMeetEndOpenScalarRingHom Wκ (nativeStructureModule Xκ) (E j k) :=
  Limits.Pi.lift_π (nativeD5OriginalKappaWindowRectangularRow K c i hi I E) j

theorem nativeD5OriginalKappaWindowRectangularHom_square {n : ℕ}
    (E : Fin n → Fin n → Bκ) :
    nativeD5OriginalKappaWindowRectangularHom K c i hi I E =
      nativeD5OriginalKappaWindowMatrixEnd K c i hi I n E := rfl

#print axioms nativeD5OriginalKappaWindowRectangularHom
#print axioms nativeD5OriginalKappaWindowRectangularHom_reads
#print axioms nativeD5OriginalKappaWindowRectangularHom_square
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
