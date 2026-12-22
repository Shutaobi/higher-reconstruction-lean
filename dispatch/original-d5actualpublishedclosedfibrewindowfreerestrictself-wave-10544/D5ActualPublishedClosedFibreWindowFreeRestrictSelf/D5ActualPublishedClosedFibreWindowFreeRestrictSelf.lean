import D5ActualPublishedClosedFibreWindowFreeRestrictIso
import D5ActualMeetEndInsideSeparated

/-! On one original fibre window the genuine augmentation of its
free meet product followed by its self-restriction iso is the
identity. Each categorical projection sees the actual original
meet absorption inverse. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1) (I : Finset (Option (Fin 5))) (n : ℕ)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Oκ" => nativeStructureModule Xκ
local notation "Cκ" => nativeActualMeetCoefficientSheaf Wκ Oκ
local notation "Fκ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n
local notation "Pκ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n

theorem nativeD5OriginalKappaWindowFreeRestrict_self :
    let l : I ⊆ I := by intro a ha; exact ha
    nativeActualMeetCoefficientAugmentationLeg Wκ Pκ ≫
      (nativeD5OriginalKappaWindowFreeRestrictIso K c i hi l n).hom = 𝟙 Pκ := by
  let X := Xκ
  let C : X.Modules := Cκ
  let P : X.Modules := Pκ
  let l : I ⊆ I := by intro a ha; exact ha
  let e := nativeActualMeetCoefficientAbsorption Wκ Wκ le_rfl Oκ
  let αP := nativeActualMeetCoefficientAugmentationLeg Wκ P
  let αC := nativeActualMeetCoefficientAugmentationLeg Wκ C
  let ψ := nativeD5OriginalKappaWindowFreeRestrictIso K c i hi l n
  let π (j : Fin n) : P ⟶ C := Limits.Pi.π Fκ j
  have abs : αC = e.hom := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro Z
    apply ConcreteCategory.hom_ext
    intro x
    change nativeActualSectionsRestriction Z.unop (Z.unop ⊓ Wκ) inf_le_left C x =
      nativeActualMeetSectionsInsideEquiv Wκ (Z.unop ⊓ Wκ) inf_le_right Oκ x
    exact nativeActualMeetRestrictToMeet_apply Wκ Z.unop Oκ x
  have nat (j : Fin n) :
      αP ≫ nativeActualMeetCoefficientModuleMap Wκ (π j) = π j ≫ αC := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro Z
    apply ConcreteCategory.hom_ext
    intro x
    let η : Z ⟶ op (Z.unop ⊓ Wκ) :=
      (homOfLE (inf_le_left : Z.unop ⊓ Wκ ≤ Z.unop)).op
    exact PresheafOfModules.naturality_apply (π j).val η x
  have row (j : Fin n) :
      ψ.hom ≫ π j = nativeActualMeetCoefficientModuleMap Wκ (π j) ≫ e.inv :=
    Limits.Pi.lift_π (fun k => nativeActualMeetCoefficientModuleMap Wκ (π k) ≫ e.inv) j
  change αP ≫ ψ.hom = 𝟙 P
  apply Limits.Pi.hom_ext
  intro j
  change (αP ≫ ψ.hom) ≫ π j = 𝟙 P ≫ π j
  calc
    _ = (αP ≫ nativeActualMeetCoefficientModuleMap Wκ (π j)) ≫ e.inv := by
      rw [Category.assoc, row j, Category.assoc]
    _ = (π j ≫ αC) ≫ e.inv :=
      congrArg (fun f : P ⟶ nativeActualMeetCoefficientSheaf Wκ C => f ≫ e.inv) (nat j)
    _ = _ := by rw [abs, Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]

#print axioms nativeD5OriginalKappaWindowFreeRestrict_self
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
