import HigherReconstruction.HR67SameFFiniteStructureCechSheafSignedEvaluation
import HigherReconstruction.HR67OriginalOrderedCechTriple

/-! The degree-one differential of the actual sheaf complex, after
evaluation on W, uses exactly the three original ordered faces.
The signs and deletion indices are the old checked ordered-triple
ones; no alternative cochain differential is introduced. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable (X : Scheme.{u}) [CompactSpace X] (W : X.Opens)
  (a b c : Fin (nativeSameFFiniteAffineSize X)) (hab : a < b) (hbc : b < c)

theorem nativeSameFFiniteCechSheafSectionCoordinates_deltaOne_ordered
    (x : chartSections W (nativeSameFFiniteStructureCechSheafCochains X 1)) :
    let q := originalOrderedTripleSlot a b c hab hbc
    let i := originalOrderedTripleFirst a b c hab hbc
    let j := originalOrderedTripleMiddle a b c hab hbc
    let k := originalOrderedTripleLast a b c hab hbc
    let r := nativeSameFFiniteCechSheafSectionRestrictions X W
    let y := nativeSameFFiniteCechSheafSectionCoordinates X W 1 x
    nativeSameFFiniteCechSheafSectionCoordinates X W 2
        (((nativeSameFFiniteStructureCechSheafDifferential X 1).val.app (op W)).hom x) q =
      r q.val i (y (face q i)) - r q.val j (y (face q j)) + r q.val k (y (face q k)) := by
  letI : CommRing (chartRing W) := CommRingCat.commRing (X.presheaf.obj (op W))
  letI (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
      Module (chartRing W) (NativeSameFFiniteCechSheafSlotSections X W s) :=
    ((nativeSameFFiniteCechStructureSlot X s).val.obj (op W)).isModule
  exact (nativeSameFFiniteCechSheafSectionCoordinates_delta X W 1 x
      (originalOrderedTripleSlot a b c hab hbc)).trans
    (originalOrderedTriple_delta₁ (B := chartRing W) a b c hab hbc
      (nativeSameFFiniteCechSheafSectionRestrictions X W)
      (nativeSameFFiniteCechSheafSectionCoordinates X W 1 x))

#print axioms nativeSameFFiniteCechSheafSectionCoordinates_deltaOne_ordered
end HigherReconstruction.D5ActualAffine
end
