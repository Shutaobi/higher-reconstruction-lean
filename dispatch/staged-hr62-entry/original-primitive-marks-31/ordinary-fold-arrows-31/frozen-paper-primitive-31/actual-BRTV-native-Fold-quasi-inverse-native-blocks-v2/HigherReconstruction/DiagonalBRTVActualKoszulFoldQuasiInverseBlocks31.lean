import HigherReconstruction.DiagonalBRTVActualKoszulFoldParityProjectedMap31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldQuasiGradedInverse31

/-! Read the actual even inverse and the two odd homotopies in the
same four parity range modules, before the bounded finite bases. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}
variable {f : A ⟶ B} (Q : ActualFoldNativeQuasiInverse31 f)

theorem foldActualQuasiInverse_closedBlock31 (p q : ℤ) (h : q%2=(p+1)%2)
    (hp : (foldParityProject31 A p).comp Q.v = Q.v.comp (foldParityProject31 B p))
    (_hq : (foldParityProject31 A q).comp Q.v = Q.v.comp (foldParityProject31 B q)) :
    (foldParityRangeD31 A p q h).comp (foldParityProjectedMap31 Q.v p p) =
      (foldParityProjectedMap31 Q.v q q).comp (foldParityRangeD31 B p q h) := by
  rw [← foldParityProjectedMap_D31,← foldParityProjectedMap_D31]
  rw [← foldParityProjectedMap_comp31 Q.v _ p p q hp,
    ← foldParityProjectedMap_comp31 (foldTotalCurved31 B) _ p q q (foldParityProject_curved31 B p q h),
    Q.closed]

theorem foldActualQuasiInverse_leftBlock31 (p q : ℤ) (h : q%2=(p+1)%2) (j : p%2=(q+1)%2)
    (hp : (foldParityProject31 A p).comp Q.v = Q.v.comp (foldParityProject31 B p))
    (hh : (foldParityProject31 B q).comp Q.b = Q.b.comp (foldParityProject31 B p)) :
    (foldParityRangeD31 B q p j).comp (foldParityProjectedMap31 Q.b p q) +
        (foldParityProjectedMap31 Q.b q p).comp (foldParityRangeD31 B p q h) =
      LinearMap.id - (foldParityRangeMap31 f p).comp (foldParityProjectedMap31 Q.v p p) := by
  rw [← foldParityProjectedMap_D31,← foldParityProjectedMap_D31,← foldParityProjectedMap_strict31]
  rw [← foldParityProjectedMap_comp31 Q.b _ p q p hh,
    ← foldParityProjectedMap_comp31 (foldTotalCurved31 B) _ p q p (foldParityProject_curved31 B p q h),
    ← foldParityProjectedMap_comp31 Q.v _ p p p hp,
    ← foldParityProjectedMap_add31,← foldParityProjectedMap_id31,← foldParityProjectedMap_sub31]
  exact congrArg (fun x : Module.End (P k I) (foldTotalCarrier31 B) => foldParityProjectedMap31 x p p) Q.left

theorem foldActualQuasiInverse_rightBlock31 (p q : ℤ) (h : q%2=(p+1)%2) (j : p%2=(q+1)%2)
    (hh : (foldParityProject31 A q).comp Q.a = Q.a.comp (foldParityProject31 A p)) :
    (foldParityRangeD31 A q p j).comp (foldParityProjectedMap31 Q.a p q) +
        (foldParityProjectedMap31 Q.a q p).comp (foldParityRangeD31 A p q h) =
      LinearMap.id - (foldParityProjectedMap31 Q.v p p).comp (foldParityRangeMap31 f p) := by
  rw [← foldParityProjectedMap_D31,← foldParityProjectedMap_D31,← foldParityProjectedMap_strict31]
  rw [← foldParityProjectedMap_comp31 Q.a _ p q p hh,
    ← foldParityProjectedMap_comp31 (foldTotalCurved31 A) _ p q p (foldParityProject_curved31 A p q h),
    ← foldParityProjectedMap_comp31 (foldTotalMap31 f) _ p p p (foldParityProject_map31 f p),
    ← foldParityProjectedMap_add31,← foldParityProjectedMap_id31,← foldParityProjectedMap_sub31]
  exact congrArg (fun x : Module.End (P k I) (foldTotalCarrier31 A) => foldParityProjectedMap31 x p p) Q.right

#print axioms foldActualQuasiInverse_closedBlock31
#print axioms foldActualQuasiInverse_leftBlock31
#print axioms foldActualQuasiInverse_rightBlock31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
