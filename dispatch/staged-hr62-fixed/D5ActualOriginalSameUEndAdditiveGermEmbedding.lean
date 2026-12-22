import D5ActualSchemePointProductPresheaf
import D5ActualNamedOldChosenEndStacksInput
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! The germ diagonal of the same original End sheaf into its own
additive stalk point product. The proof uses the actual sheaf
and detects equality by its actual germs. It is not yet an
O-linear embedding or an injective presentation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U
local notation "E₀" => nativeActualMeetEndModuleSheaf T₀

abbrev nativeD5OriginalSameUEndStalkGroups : (literalSixChartScheme K) → AddCommGrpCat.{u} :=
  fun x => (E₀).val.presheaf.stalk x

def nativeD5OriginalSameUEndAdditiveGermEmbedding :
    (E₀).val.presheaf ⟶
      nativeActualSchemePointProductPresheaf (nativeD5OriginalSameUEndStalkGroups K U) where
  app V := AddCommGrpCat.ofHom
    { toFun := fun z x => (E₀).val.presheaf.germ V.unop x.val x.property z
      map_zero' := by
        funext x
        exact map_zero ((E₀).val.presheaf.germ V.unop x.val x.property)
      map_add' := by
        intro x y
        funext p
        exact map_add ((E₀).val.presheaf.germ V.unop p.val p.property) x y }
  naturality V W f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    funext x
    exact TopCat.Presheaf.germ_res_apply' (E₀).val.presheaf f x.val x.property z

theorem nativeD5OriginalSameUEndAdditiveGermEmbedding_injective
    (V : (literalSixChartScheme K).Opens) :
    Function.Injective (fun x : chartSections V E₀ =>
      (nativeD5OriginalSameUEndAdditiveGermEmbedding K U).app (op V) x) := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of (literalSixChartScheme K)) :=
    ⟨(E₀).val.presheaf, (E₀).isSheaf⟩
  intro x y h
  apply TopCat.Presheaf.section_ext F V x y
  intro p hp
  exact congrArg (fun w : NativeActualSchemePointProductSections
    (nativeD5OriginalSameUEndStalkGroups K U) V => w ⟨p, hp⟩) h

#print axioms nativeD5OriginalSameUEndAdditiveGermEmbedding
#print axioms nativeD5OriginalSameUEndAdditiveGermEmbedding_injective
end HigherReconstruction.D5ActualAffine
end
