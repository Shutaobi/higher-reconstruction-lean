import D5ActualPublishedClosedFibreWindowFreeRestrictHom
import D5ActualPublishedClosedFibreWindowScalarAbsorption
import Mathlib.CategoryTheory.Preadditive.Basic

/-! The actual free-face morphism intertwines the restricted original
matrix with entrywise β on the smaller literal window. This is a
sheaf-morphism identity before any single-window section evaluation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable {I J : Finset (Option (Fin 5))} (h : I ⊆ J) (n : ℕ)

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Vκ" => publishedClosedFibreFiniteOpen K c i hi J
local notation "Oκ" => nativeStructureModule Xκ
local notation "Bσ" => NativeD5OriginalKappaFibreWindowRing K c i hi I
local notation "Bτ" => NativeD5OriginalKappaFibreWindowRing K c i hi J
local notation "Fσ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n
local notation "Fτ" => nativeD5OriginalKappaWindowFreeFamily K c i hi J n
local notation "Pσ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n
local notation "Pτ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi J n
local notation "φσ" => nativeD5OriginalKappaWindowMatrixEnd K c i hi I n
local notation "φτ" => nativeD5OriginalKappaWindowMatrixEnd K c i hi J n

theorem nativeD5OriginalKappaWindowMatrix_restrict (E : Fin n → Fin n → Bσ) :
    let β := nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi
    let ψ := nativeD5OriginalKappaWindowFreeRestrictHom K c i hi h n
    nativeActualMeetCoefficientModuleMap Vκ (φσ E) ≫ ψ =
      ψ ≫ φτ (fun j k => β (E j k)) := by
  let X := Xκ
  let Cσ : X.Modules := nativeActualMeetCoefficientSheaf Wκ Oκ
  let Cτ : X.Modules := nativeActualMeetCoefficientSheaf Vκ Oκ
  let R : X.Modules := nativeActualMeetCoefficientSheaf Vκ Pσ
  let N : X.Modules := nativeActualMeetCoefficientSheaf Vκ Cσ
  let a : Cτ ≅ N := nativeActualMeetCoefficientAbsorption Wκ Vκ
    (actualPublishedKappaFiniteWindow_le K c i hi h) Oκ
  let ψ : R ⟶ Pτ := nativeD5OriginalKappaWindowFreeRestrictHom K c i hi h n
  let β := nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi
  let E' (j k : Fin n) : Bτ := β (E j k)
  let πσ (j : Fin n) : Pσ ⟶ Cσ := Limits.Pi.π Fσ j
  let πτ (j : Fin n) : Pτ ⟶ Cτ := Limits.Pi.π Fτ j
  let σσ : Bσ →+* End Cσ := nativeActualMeetEndOpenScalarRingHom Wκ Oκ
  let στ : Bτ →+* End Cτ := nativeActualMeetEndOpenScalarRingHom Vκ Oκ
  let m : (Pσ ⟶ Cσ) →+ (R ⟶ N) :=
    { toFun := nativeActualMeetCoefficientModuleMap Vκ
      map_zero' := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro Z
        apply ConcreteCategory.hom_ext
        intro z
        rfl
      map_add' := by
        intro f g
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro Z
        apply ConcreteCategory.hom_ext
        intro z
        rfl }
  have mcomp {D F G : X.Modules} (f : D ⟶ F) (g : F ⟶ G) :
      nativeActualMeetCoefficientModuleMap Vκ (f ≫ g) =
        nativeActualMeetCoefficientModuleMap Vκ f ≫ nativeActualMeetCoefficientModuleMap Vκ g := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro Z
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  have mreads (f : Pσ ⟶ Cσ) : m f = nativeActualMeetCoefficientModuleMap Vκ f := rfl
  have row (j : Fin n) : ψ ≫ πτ j = m (πσ j) ≫ a.inv :=
    Limits.Pi.lift_π (fun k => m (πσ k) ≫ a.inv) j
  change nativeActualMeetCoefficientModuleMap Vκ (φσ E) ≫ ψ = ψ ≫ φτ E'
  apply Limits.Pi.hom_ext
  intro j
  change (nativeActualMeetCoefficientModuleMap Vκ (φσ E) ≫ ψ) ≫ πτ j =
    (ψ ≫ φτ E') ≫ πτ j
  calc
    _ = nativeActualMeetCoefficientModuleMap Vκ (φσ E) ≫ (m (πσ j) ≫ a.inv) := by
      rw [Category.assoc, row]
    _ = m (φσ E ≫ πσ j) ≫ a.inv := by
      change _ = nativeActualMeetCoefficientModuleMap Vκ (φσ E ≫ πσ j) ≫ a.inv
      rw [mreads (πσ j), mcomp, Category.assoc]
    _ = m (∑ k : Fin n, πσ k ≫ σσ (E j k)) ≫ a.inv :=
      congrArg (fun f : Pσ ⟶ Cσ => m f ≫ a.inv)
        (nativeD5OriginalKappaWindowMatrixEnd_reads K c i hi I n E j)
    _ = ∑ k : Fin n, (ψ ≫ πτ k) ≫ στ (E' j k) := by
      rw [map_sum, Preadditive.sum_comp]
      apply Finset.sum_congr rfl
      intro k _
      change nativeActualMeetCoefficientModuleMap Vκ (πσ k ≫ σσ (E j k)) ≫ a.inv =
        (ψ ≫ πτ k) ≫ στ (E' j k)
      calc
        _ = nativeActualMeetCoefficientModuleMap Vκ (πσ k) ≫
            (nativeActualMeetCoefficientModuleMap Vκ (σσ (E j k)) ≫ a.inv) := by
          rw [mcomp, Category.assoc]
        _ = nativeActualMeetCoefficientModuleMap Vκ (πσ k) ≫ (a.inv ≫ στ (E' j k)) :=
          congrArg (fun g : N ⟶ Cτ => nativeActualMeetCoefficientModuleMap Vκ (πσ k) ≫ g)
            (nativeD5OriginalKappaWindowScalar_absorption K c i hi h (E j k))
        _ = _ := by rw [← Category.assoc, row, mreads (πσ k)]
    _ = ψ ≫ (∑ k : Fin n, πτ k ≫ στ (E' j k)) := by
      rw [Preadditive.comp_sum]
      simp only [Category.assoc]
    _ = _ := by rw [Category.assoc, nativeD5OriginalKappaWindowMatrixEnd_reads K c i hi J n E' j]

#print axioms nativeD5OriginalKappaWindowMatrix_restrict
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
