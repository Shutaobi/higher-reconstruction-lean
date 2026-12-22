import D5ActualOriginalSameUExtTwistLinear
import D5ActualOriginalSameUExtTwistNaturality
import D5ActualOriginalCechProductModuleSheaf

/-! The actual pair twisting term is an ordinary sheaf-module
map of the original two coefficient products. This is before
taking any kernel and uses the genuine same-T scalar action. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T) ⊤ 1)

def nativeD5OriginalSameUExtTwistAddNat :
    nativeD5OriginalCechProductPresheaf K T 0 ⟶ nativeD5OriginalCechProductPresheaf K T 1 where
  app U := AddCommGrpCat.ofHom (nativeD5OriginalSameUExtTwistLinear K T c U.unop).toAddMonoidHom
  naturality := by
    intro U V f
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro y
    exact (nativeD5OriginalSameUExtTwist_restrict K T (leOfHom f.unop) c y).symm

def nativeD5OriginalSameUExtTwistMorph :
    nativeD5OriginalCechProductModuleSheaf K T 0 ⟶ nativeD5OriginalCechProductModuleSheaf K T 1 := by
  refine ⟨PresheafOfModules.homMk (nativeD5OriginalSameUExtTwistAddNat K T c) ?_⟩
  intro V r y
  exact (nativeD5OriginalSameUExtTwistLinear K T c V.unop).map_smul r y

theorem nativeD5OriginalSameUExtTwistMorph_sections
    (V : (literalSixChartScheme K).Opens) (y : NativeD5OriginalCechSectionSlots K T V 0) :
    ((nativeD5OriginalSameUExtTwistMorph K T c).val.app (op V) y :
        NativeD5OriginalCechSectionSlots K T V 1) = nativeD5OriginalSameUExtTwist K T c V y := rfl

#print axioms nativeD5OriginalSameUExtTwistAddNat
#print axioms nativeD5OriginalSameUExtTwistMorph
#print axioms nativeD5OriginalSameUExtTwistMorph_sections
end HigherReconstruction.D5ActualAffine
end
