import HigherReconstruction.DiagonalGradedProjection
import HigherReconstruction.DiagonalComparisonClasses

/-!
# The inverse isomorphism really is corrected lifting on cycles

The raw corrected section need not be linear over S₀. We obtain
linearity on cohomology by the inverse of the acyclic cover.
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

abbrev KH (n : ℤ) := H (complex F) n
abbrev EH (n : ℤ) := H (endComplex (embedPotential F)) n

def toEnd (n : ℤ) : KH F n ≃ₗ[Coeff k I] EH F n :=
  (iso (projection F) (projection_cover F).quasi n).symm

def lifted (x : cycles (complex F) n) : cycles (endComplex (embedPotential F)) n :=
  ⟨liftAt F x.val,lift_closed F x.property⟩

theorem toEnd_cls (x : cycles (complex F) n) :
    toEnd F n (cls (complex F) n x) =
      cls (endComplex (embedPotential F)) n (lifted F x) := by
  apply (iso (projection F) (projection_cover F).quasi n).injective
  rw [toEnd,LinearEquiv.apply_symm_apply,iso_cls]
  exact congrArg (cls (complex F) n) (Subtype.ext (section_at F x.val).symm)

def oneCycle : cycles (complex F) 0 :=
  ⟨⟨1,Form.one (Axis k I)⟩,Subtype.ext (CliffordAlgebra.contractLeft_one 0 (row (diagonalWeight F)))⟩

def unit : KH F 0 := cls (complex F) 0 (oneCycle F)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 100000 in
omit [CharZero k] in
theorem lift_one_word : liftEnd F 1 = 1 := by
  rw [liftEnd,map_one]
  exact symm_one period (corr (embedPotential F))

theorem toEnd_one : toEnd F 0 (unit F) = identityClass (embedPotential F) := by
  rw [unit,toEnd_cls,identityClass]
  apply congrArg (cls (endComplex (embedPotential F)) 0)
  apply Subtype.ext
  apply Subtype.ext
  exact lift_one_word F

theorem closed (x : cycles (complex F) n) : koszul F x.val.val = 0 :=
  congrArg Subtype.val (show (complex F).d n x.val = 0 from x.property)

def wedgeCycle (x : cycles (complex F) n) (y : cycles (complex F) m) :
    cycles (complex F) (n+m) :=
  ⟨⟨x.val.val*y.val.val,Form.mul x.val.property y.val.property⟩,
    Subtype.ext (closed_product F (closed F x) (closed F y))⟩

def exterior (x : KH F n) (y : KH F m) : KH F (n+m) :=
  cls (complex F) (n+m) (wedgeCycle F (pick _ _ x) (pick _ _ y))

#print axioms toEnd_cls
#print axioms toEnd_one
#print axioms wedgeCycle
end
end HigherReconstruction.DiagonalForms
