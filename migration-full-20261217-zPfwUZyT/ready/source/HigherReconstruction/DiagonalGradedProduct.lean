import HigherReconstruction.DiagonalGradedClasses
import HigherReconstruction.DiagonalEndProduct

/-!
# The exterior product is the composition product, in every integer degree

Choosing representatives to define the left product is harmless: the
last theorem proves its formula on every pair of representatives.
-/
namespace HigherReconstruction.DiagonalForms
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open DiagonalWeights DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
open DiagonalWick DiagonalWord DiagonalTower
variable (F : P k I)
open DiagonalClasses DiagonalComparison DiagonalEnriched
variable [CharZero k] {n m : ℤ}

omit [CharZero k] in
theorem exact_to_boundary {q : ℤ} (x : (endComplex (embedPotential F)).X q)
    (h : ∃ z, diff F z = x.val) :
    x ∈ boundaries (endComplex (embedPotential F)) q := by
  obtain ⟨l,rfl⟩ : ∃ l : ℤ, q=l+1 := ⟨q-1,by omega⟩
  obtain ⟨z,hz⟩ := h
  exact (boundary_at x).mpr ⟨⟨cut l z, cut_degree l z⟩,Subtype.ext (lift_primitive F x.property hz)⟩

theorem lift_mul (x : cycles (complex F) n) (y : cycles (complex F) m) :
    cls (endComplex (embedPotential F)) (n+m) (endCycle (lifted F x) (lifted F y)) =
      cls (endComplex (embedPotential F)) (n+m) (lifted F (wedgeCycle F x y)) := by
  apply (cls_eq _ _).mpr
  exact exact_to_boundary F _ (lift_product F (closed F x) (closed F y))

theorem toEnd_mul (x : KH F n) (y : KH F m) :
    toEnd F (n+m) (exterior F x y) = endMult (toEnd F n x) (toEnd F m y) := by
  rw [exterior,toEnd_cls,← lift_mul,← endMult_cls,← toEnd_cls,← toEnd_cls,cls_pick,cls_pick]

theorem exterior_cls (x : cycles (complex F) n) (y : cycles (complex F) m) :
    exterior F (cls (complex F) n x) (cls (complex F) m y) = cls (complex F) (n+m) (wedgeCycle F x y) := by
  apply (toEnd F _).injective
  rw [toEnd_mul,toEnd_cls,toEnd_cls,endMult_cls,lift_mul,toEnd_cls]

#print axioms lift_mul
#print axioms toEnd_mul
#print axioms exterior_cls
end
end HigherReconstruction.DiagonalForms
