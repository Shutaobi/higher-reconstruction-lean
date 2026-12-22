import D5ActualMeetCoefficientAbsorption
import D5ActualMeetEndOpenModule
import D5ActualPublishedClosedFibreSameOldUFaceScalar

/-! Restrict the literal O(W_I) scalar endomorphism of the actual
fibre meet sheaf to W_J. Across the actual absorption map, it is
the scalar endomorphism for the genuine β of that coefficient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable {I J : Finset (Option (Fin 5))} (h : I ⊆ J)

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Vκ" => publishedClosedFibreFiniteOpen K c i hi J
local notation "Oκ" => nativeStructureModule Xκ
local notation "Bκ" => NativeD5OriginalKappaFibreWindowRing K c i hi I

theorem nativeD5OriginalKappaWindowScalar_absorption
    (a : Bκ) :
    let l := actualPublishedKappaFiniteWindow_le K c i hi h
    let e := nativeActualMeetCoefficientAbsorption Wκ Vκ l Oκ
    nativeActualMeetCoefficientModuleMap Vκ (nativeActualMeetEndOpenScalarRingHom Wκ Oκ a) ≫ e.inv =
      e.inv ≫ nativeActualMeetEndOpenScalarRingHom Vκ Oκ
        (nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi a) := by
  let X := Xκ
  let Cσ : X.Modules := nativeActualMeetCoefficientSheaf Wκ Oκ
  let Cτ : X.Modules := nativeActualMeetCoefficientSheaf Vκ Oκ
  let N : X.Modules := nativeActualMeetCoefficientSheaf Vκ Cσ
  let l : Vκ ≤ Wκ := actualPublishedKappaFiniteWindow_le K c i hi h
  let A : Cτ ≅ N := nativeActualMeetCoefficientAbsorption Wκ Vκ l Oκ
  let β := nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi
  let f : Cσ ⟶ Cσ := nativeActualMeetEndOpenScalarRingHom Wκ Oκ a
  let g : Cτ ⟶ Cτ := nativeActualMeetEndOpenScalarRingHom Vκ Oκ (β a)
  let F : N ⟶ N := nativeActualMeetCoefficientModuleMap Vκ f
  change F ≫ A.inv = A.inv ≫ g
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Z
  apply ConcreteCategory.hom_ext
  intro z
  let T := Z.unop ⊓ Vκ
  let p : T ≤ Vκ := inf_le_right
  let e := nativeActualMeetSectionsInsideEquiv Wκ T (p.trans l) Oκ
  let x : chartSections T Cσ := z
  let y : chartSections T Oκ := e.symm x
  have hx : e y = x := e.apply_symm_apply x
  have hl :
      e.symm (f.val.app (op T) x) =
        nativeActualOpenRingRestriction Wκ T (p.trans l) a • y := by
    calc
      _ = e.symm (f.val.app (op T) (e y)) :=
        congrArg (fun w : chartSections T Cσ => e.symm (f.val.app (op T) w)) hx.symm
      _ = nativeActualMeetInsideEndRead Wκ T (p.trans l) Oκ f y := rfl
      _ = _ :=
        LinearMap.congr_fun (nativeActualMeetEndOpenScalar_insideRead Wκ T (p.trans l) Oκ a) y
  have hr : nativeActualOpenRingRestriction Wκ T (p.trans l) a =
      nativeActualOpenRingRestriction Vκ T p (β a) :=
    nativeActualOpenRingRestriction_comp_apply Wκ Vκ T l p a
  have hg : g.val.app Z y = nativeActualOpenRingRestriction Vκ T p (β a) • y :=
    nativeActualMeetEndOpenScalar_eval Vκ Z.unop Oκ (β a) y
  have hy : A.inv.val.app Z z = y :=
    nativeActualMeetCoefficientAbsorption_inv_sections Wκ Vκ l Oκ Z.unop x
  change A.inv.val.app Z (F.val.app Z z) = g.val.app Z (A.inv.val.app Z z)
  calc
    _ = e.symm (f.val.app (op T) x) :=
      nativeActualMeetCoefficientAbsorption_inv_sections Wκ Vκ l Oκ Z.unop (F.val.app Z z)
    _ = nativeActualOpenRingRestriction Wκ T (p.trans l) a • y := hl
    _ = nativeActualOpenRingRestriction Vκ T p (β a) • y :=
      congrArg (fun b : chartRing T => b • y) hr
    _ = g.val.app Z y := hg.symm
    _ = _ := congrArg (fun w : chartSections Z.unop Cτ => g.val.app Z w) hy.symm

#print axioms nativeD5OriginalKappaWindowScalar_absorption
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
