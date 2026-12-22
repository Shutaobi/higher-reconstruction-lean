import D5ActualPublishedClosedFibreWindowMatrixEnd
import Mathlib.CategoryTheory.Preadditive.Basic

/-! Composition of the actual sheaf matrix operators is the
literal scalar matrix product. In particular an idempotent of the
genuine section ring gives an idempotent of the same window sheaf. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable (I : Finset (Option (Fin 5))) (n : ℕ)

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Bκ" => NativeD5OriginalKappaFibreWindowRing K c i hi I
local notation "Cκ" => nativeActualMeetCoefficientSheaf Wκ (nativeStructureModule Xκ)
local notation "Fκ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n
local notation "φκ" => nativeD5OriginalKappaWindowMatrixEnd K c i hi I n

theorem nativeD5OriginalKappaWindowMatrixEnd_comp (E F : Fin n → Fin n → Bκ) :
    φκ E ≫ φκ F = φκ (fun j k => ∑ a : Fin n, F j a * E a k) := by
  let σ : Bκ →+* End Cκ := nativeActualMeetEndOpenScalarRingHom Wκ (nativeStructureModule Xκ)
  have scalar (r s : Bκ) : σ r ≫ σ s = σ (s * r) := by
    change σ s * σ r = σ (s * r)
    exact (σ.map_mul s r).symm
  let π (a : Fin n) := Limits.Pi.π Fκ a
  have row (A : Fin n → Fin n → Bκ) (j : Fin n) :
      φκ A ≫ π j = ∑ k : Fin n, π k ≫ σ (A j k) :=
    nativeD5OriginalKappaWindowMatrixEnd_reads K c i hi I n A j
  apply Limits.Pi.hom_ext
  intro j
  change (φκ E ≫ φκ F) ≫ π j = φκ (fun j k => ∑ a : Fin n, F j a * E a k) ≫ π j
  calc
    _ = φκ E ≫ (∑ a : Fin n, π a ≫ σ (F j a)) := by rw [Category.assoc, row F j]
    _ = ∑ a : Fin n, (∑ k : Fin n, π k ≫ σ (E a k)) ≫ σ (F j a) := by
      rw [Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Category.assoc, row E a]
    _ = ∑ a : Fin n, ∑ k : Fin n, π k ≫ σ (F j a * E a k) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Preadditive.sum_comp]
      apply Finset.sum_congr rfl
      intro k _
      rw [Category.assoc, scalar]
    _ = ∑ k : Fin n, ∑ a : Fin n, π k ≫ σ (F j a * E a k) := Finset.sum_comm
    _ = ∑ k : Fin n, π k ≫ σ (∑ a : Fin n, F j a * E a k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [map_sum, Preadditive.comp_sum]
    _ = _ := (row (fun j k => ∑ a : Fin n, F j a * E a k) j).symm

theorem nativeD5OriginalKappaWindowMatrixEnd_idempotent (E : Fin n → Fin n → Bκ)
    (idem : ∀ j k, (∑ a : Fin n, E j a * E a k) = E j k) :
    φκ E ≫ φκ E = φκ E :=
  (nativeD5OriginalKappaWindowMatrixEnd_comp K c i hi I n E E).trans
    (congrArg (φκ) (funext fun j => funext (idem j)))

#print axioms nativeD5OriginalKappaWindowMatrixEnd_comp
#print axioms nativeD5OriginalKappaWindowMatrixEnd_idempotent
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
