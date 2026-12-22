import D5ActualOriginalIndependentOldStalkDomain
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-! Every actual open of the literal independent old scheme has
reduced section ring. The proof uses its separately verified
original stalk domains and its own structure sheaf, not a
replacement reduced scheme. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem independentOldRaw_open_isReduced (V : (independentOldRawScheme K).Opens) :
    _root_.IsReduced ((independentOldRawScheme K).presheaf.obj (op V)) := by
  let Y := independentOldRawScheme K
  refine ⟨fun a ha => ?_⟩
  apply TopCat.Presheaf.section_ext Y.sheaf V a 0
  intro x hx
  letI : IsDomain (Y.presheaf.stalk x) := independentOldRaw_stalk_isDomain K x
  let g := (Y.presheaf.germ V x hx).hom
  have hzero : g a = 0 := (ha.map g).eq_zero
  exact hzero.trans (map_zero g).symm

#print axioms independentOldRaw_open_isReduced
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
end
