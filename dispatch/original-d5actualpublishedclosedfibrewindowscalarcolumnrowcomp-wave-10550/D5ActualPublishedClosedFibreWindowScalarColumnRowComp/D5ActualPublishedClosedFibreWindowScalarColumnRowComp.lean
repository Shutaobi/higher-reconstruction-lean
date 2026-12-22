import D5ActualPublishedClosedFibreWindowScalarColumnRow
import Mathlib.CategoryTheory.Preadditive.Basic

/-! The actual literal scalar column is acted on by the original
free matrix, and its composite with a scalar row is exactly their
pairing as a scalar End on the genuine structure meet. -/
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
local notation "Cκ" => nativeActualMeetCoefficientSheaf Wκ (nativeStructureModule Xκ)
local notation "Pκ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n
local notation "Fκ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n
local notation "σκ" => nativeActualMeetEndOpenScalarRingHom Wκ (nativeStructureModule Xκ)
local notation "colκ" => nativeD5OriginalKappaWindowScalarColumn K c i hi I n
local notation "rowκ" => nativeD5OriginalKappaWindowScalarRow K c i hi I n
local notation "φκ" => nativeD5OriginalKappaWindowMatrixEnd K c i hi I n

theorem nativeD5OriginalKappaWindowScalarColumn_comp_matrix
    (v : Fin n → Bκ) (E : Fin n → Fin n → Bκ) :
    colκ v ≫ φκ E = colκ (fun j => ∑ k : Fin n, E j k * v k) := by
  let π (j : Fin n) : Pκ ⟶ Cκ := Limits.Pi.π Fκ j
  let σ : Bκ →+* End Cκ := σκ
  have mul (r s : Bκ) : σ r ≫ σ s = σ (s * r) :=
    (σ.map_mul s r).symm
  have col (w : Fin n → Bκ) (j : Fin n) : colκ w ≫ π j = σ (w j) :=
    nativeD5OriginalKappaWindowScalarColumn_reads K c i hi I n w j
  have row (j : Fin n) : φκ E ≫ π j = ∑ k : Fin n, π k ≫ σ (E j k) :=
    nativeD5OriginalKappaWindowMatrixEnd_reads K c i hi I n E j
  apply Limits.Pi.hom_ext
  intro j
  change (colκ v ≫ φκ E) ≫ π j = colκ (fun j => ∑ k : Fin n, E j k * v k) ≫ π j
  calc
    _ = colκ v ≫ (∑ k : Fin n, π k ≫ σ (E j k)) := by rw [Category.assoc, row j]
    _ = ∑ k : Fin n, (colκ v ≫ π k) ≫ σ (E j k) := by
      simp only [Preadditive.comp_sum, Category.assoc]
    _ = ∑ k : Fin n, σ (E j k * v k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [col v k, mul]
    _ = σ (∑ k : Fin n, E j k * v k) := (map_sum σ _ _).symm
    _ = _ := (col (fun j => ∑ k : Fin n, E j k * v k) j).symm

theorem nativeD5OriginalKappaWindowScalarColumn_comp_row
    (v w : Fin n → Bκ) :
    colκ v ≫ rowκ w = σκ (∑ k : Fin n, w k * v k) := by
  let π (j : Fin n) : Pκ ⟶ Cκ := Limits.Pi.π Fκ j
  let σ : Bκ →+* End Cκ := σκ
  have mul (r s : Bκ) : σ r ≫ σ s = σ (s * r) :=
    (σ.map_mul s r).symm
  have col (j : Fin n) : colκ v ≫ π j = σ (v j) :=
    nativeD5OriginalKappaWindowScalarColumn_reads K c i hi I n v j
  change colκ v ≫ (∑ k : Fin n, π k ≫ σ (w k)) = σ (∑ k : Fin n, w k * v k)
  calc
    _ = ∑ k : Fin n, (colκ v ≫ π k) ≫ σ (w k) := by
      simp only [Preadditive.comp_sum, Category.assoc]
    _ = ∑ k : Fin n, σ (w k * v k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [col k, mul]
    _ = _ := (map_sum σ _ _).symm

#print axioms nativeD5OriginalKappaWindowScalarColumn_comp_matrix
#print axioms nativeD5OriginalKappaWindowScalarColumn_comp_row
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
