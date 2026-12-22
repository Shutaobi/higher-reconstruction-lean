import D5ActualDualBlockUnit
import D5ActualDualBlockProjection

/-! The constructed dual uses the same split structure mark with
its arrows interchanged. The proof tests the genuine global unit,
not just an affine scalar value at a chosen chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem nativeActualDualBlockMark_split
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) :
    nativeActualDualBlockUnit p ≫ nativeActualDualBlockProjection j = 𝟙 (nativeStructureModule X) := by
  apply nativeActualUnitArrow_eq_of_globalUnit (nativeStructureModule X)
  let W : X.Opens := ⊤
  change (nativeActualDualBlockProjection j).val.app (op W)
    ((nativeActualDualBlockUnit p).val.app (op W) (1 : chartRing W)) = (1 : chartRing W)
  rw [nativeActualDualBlockProjection_sections, nativeActualDualBlockUnit_one,
    nativeActualMeetInsideMorphismRead_global]
  exact congrArg (fun f : nativeStructureModule X ⟶ nativeStructureModule X =>
    f.val.app (op W) (1 : chartRing W)) split

#print axioms nativeActualDualBlockMark_split
end HigherReconstruction.D5ActualAffine
end
