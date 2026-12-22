import D5ActualPublishedClosedFibreWindowRectangularHom
import Mathlib.CategoryTheory.Preadditive.Basic

/-! Composition of two possibly different-rank coefficient matrices
is the literal rectangular matrix product on the genuine free
meet sheaves of this one original fibre window. -/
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
local notation "Rκ" => nativeD5OriginalKappaWindowRectangularHom K c i hi I

theorem nativeD5OriginalKappaWindowRectangularHom_comp {m n l : ℕ}
    (E : Fin m → Fin n → Bκ) (F : Fin l → Fin m → Bκ) :
    Rκ E ≫ Rκ F = Rκ (fun j k => ∑ a : Fin m, F j a * E a k) := by
  let σ : Bκ →+* End Cκ := nativeActualMeetEndOpenScalarRingHom Wκ (nativeStructureModule Xκ)
  have scalar (r s : Bκ) : σ r ≫ σ s = σ (s * r) := by
    change σ s * σ r = σ (s * r)
    exact (σ.map_mul s r).symm
  let π (n : ℕ) (a : Fin n) : Pκ n ⟶ Cκ := Limits.Pi.π (Fκ n) a
  have row {b a : ℕ} (Z : Fin b → Fin a → Bκ) (j : Fin b) :
      Rκ Z ≫ π b j = ∑ k : Fin a, π a k ≫ σ (Z j k) :=
    nativeD5OriginalKappaWindowRectangularHom_reads K c i hi I Z j
  apply Limits.Pi.hom_ext
  intro j
  change (Rκ E ≫ Rκ F) ≫ π l j =
    Rκ (fun j k => ∑ a : Fin m, F j a * E a k) ≫ π l j
  calc
    _ = Rκ E ≫ (∑ a : Fin m, π m a ≫ σ (F j a)) := by rw [Category.assoc, row F j]
    _ = ∑ a : Fin m, (∑ k : Fin n, π n k ≫ σ (E a k)) ≫ σ (F j a) := by
      rw [Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Category.assoc, row E a]
    _ = ∑ a : Fin m, ∑ k : Fin n, π n k ≫ σ (F j a * E a k) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Preadditive.sum_comp]
      apply Finset.sum_congr rfl
      intro k _
      rw [Category.assoc, scalar]
    _ = ∑ k : Fin n, ∑ a : Fin m, π n k ≫ σ (F j a * E a k) := Finset.sum_comm
    _ = ∑ k : Fin n, π n k ≫ σ (∑ a : Fin m, F j a * E a k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [map_sum, Preadditive.comp_sum]
    _ = _ := (row (fun j k => ∑ a : Fin m, F j a * E a k) j).symm

#print axioms nativeD5OriginalKappaWindowRectangularHom_comp
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
