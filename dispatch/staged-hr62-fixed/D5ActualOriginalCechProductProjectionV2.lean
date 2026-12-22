import D5ActualOriginalCechProductModuleSheaf

/-! Projection from the actual original Čech product to one
original coefficient is a genuine module-sheaf arrow with the
literal coordinate evaluation on every open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalCechProductProjection (n : ℕ) (s : Intersection 6 n) :
    nativeD5OriginalCechProductModuleSheaf K T n ⟶ nativeD5OriginalCechCoefficientSheaf K T s.val := by
  let A := nativeD5OriginalCechProductModuleSheaf K T n
  let B := nativeD5OriginalCechCoefficientSheaf K T s.val
  let p : A.val.presheaf ⟶ B.val.presheaf :=
    { app := fun V => AddCommGrpCat.ofHom
        ((LinearMap.proj s : NativeD5OriginalCechSectionSlots K T V.unop n →ₗ[chartRing V.unop]
          chartSections V.unop (nativeD5OriginalCechCoefficientSheaf K T s.val)).toAddMonoidHom)
      naturality := by
        intro U V f
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro z
        exact nativeD5OriginalCechProductPresheaf_map_apply K T n f z s }
  refine ⟨PresheafOfModules.homMk p ?_⟩
  intro V r z
  rfl

theorem nativeD5OriginalCechProductProjection_sections (n : ℕ) (s : Intersection 6 n)
    (V : (literalSixChartScheme K).Opens) (z : NativeD5OriginalCechSectionSlots K T V n) :
    (nativeD5OriginalCechProductProjection K T n s).val.app (op V) z = z s :=
  rfl

#print axioms nativeD5OriginalCechProductProjection
#print axioms nativeD5OriginalCechProductProjection_sections
end HigherReconstruction.D5ActualAffine
end
