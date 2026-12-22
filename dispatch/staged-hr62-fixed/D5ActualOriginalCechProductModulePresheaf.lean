import D5ActualOriginalCechProductPresheaf

/-! The actual product sections retain the pointwise scalar action
of the original structure sheaf. Their restriction is semilinear
over the actual scalar restriction, in each original coefficient. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalCechProductModulePresheaf (n : ℕ) :
    PresheafOfModules (literalSixChartScheme K).ringCatSheaf.val := by
  let X := literalSixChartScheme K
  let F := nativeD5OriginalCechProductPresheaf K T n
  letI (V : X.Opensᵒᵖ) : Module (X.ringCatSheaf.val.obj V) (F.obj V) :=
    show Module (chartRing V.unop) (NativeD5OriginalCechSectionSlots K T V.unop n) from inferInstance
  have hlin ⦃U V : X.Opensᵒᵖ⦄ (f : U ⟶ V) (r : X.ringCatSheaf.val.obj U) (x : F.obj U) :
      F.map f (r • x) = (X.ringCatSheaf.val.map f).hom r • F.map f x := by
    funext s
    let C := nativeD5OriginalCechCoefficientSheaf K T s.val
    let y : chartSections U.unop C := x s
    let r₀ : chartRing U.unop := r
    let r₁ : chartRing V.unop := (X.ringCatSheaf.val.map f).hom r
    have linear : (C.val.presheaf.map f (r₀ • y) : chartSections V.unop C) =
        (r₁ • C.val.presheaf.map f y : chartSections V.unop C) :=
      C.val.map_smul f r₀ y
    calc
      _ = (C.val.presheaf.map f (r₀ • y) : chartSections V.unop C) :=
        nativeD5OriginalCechProductPresheaf_map_apply K T n f (r • x) s
      _ = (r₁ • C.val.presheaf.map f y : chartSections V.unop C) := linear
      _ = _ := congrArg (fun z : chartSections V.unop C => r₁ • z)
        (nativeD5OriginalCechProductPresheaf_map_apply K T n f x s).symm
  exact PresheafOfModules.ofPresheaf F hlin

theorem nativeD5OriginalCechProductModulePresheaf_read (n : ℕ) :
    (nativeD5OriginalCechProductModulePresheaf K T n).presheaf =
      nativeD5OriginalCechProductPresheaf K T n := rfl

#print axioms nativeD5OriginalCechProductModulePresheaf
#print axioms nativeD5OriginalCechProductModulePresheaf_read
end HigherReconstruction.D5ActualAffine
end
