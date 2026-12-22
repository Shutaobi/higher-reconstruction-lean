import D5ActualOriginalCechProductPresheaf
import D5ActualOriginalCechSectionMapsOpenNaturality

/-! The actual original differential and augmentation are natural
on the same coefficient product presheaves. Their components
are the already checked section maps, not a new differential. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalCechProductPresheafDifferential (n : ℕ) :
    nativeD5OriginalCechProductPresheaf K T n ⟶ nativeD5OriginalCechProductPresheaf K T (n + 1) where
  app U := AddCommGrpCat.ofHom (nativeD5OriginalCechSectionDifferential K T U.unop n).toAddMonoidHom
  naturality := by
    intro U V f
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro c
    exact (nativeD5OriginalCechSectionDifferential_openRestriction K T (leOfHom f.unop) n c).symm

def nativeD5OriginalCechProductPresheafAugmentation :
    T.val.presheaf ⟶ nativeD5OriginalCechProductPresheaf K T 0 where
  app U := AddCommGrpCat.ofHom (nativeD5OriginalCechSectionAugmentation K T U.unop).toAddMonoidHom
  naturality := by
    intro U V f
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    let h : V.unop ≤ U.unop := leOfHom f.unop
    have same : (homOfLE h).op = f := Subsingleton.elim _ _
    have square := nativeD5OriginalCechSectionAugmentation_openRestriction K T h x
    rw [same] at square
    exact square.symm

#print axioms nativeD5OriginalCechProductPresheafDifferential
#print axioms nativeD5OriginalCechProductPresheafAugmentation
end HigherReconstruction.D5ActualAffine
end
