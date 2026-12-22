import HigherReconstruction.HHBarCharPolyJetHochIndex31
import HigherReconstruction.HHBarCharPrismOriginalUnaryInternal31

/-! Only the native unary internal term in the original residual
convention. On i → j the degree changes are the two unary index reads.
No operations on arbitrary arity families or class restriction asserted. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}
variable (M : Omission T b) (S : Finset I) (h : S ⊆ T) (N : ℕ)

abbrev literalPolyJetHochUnaryFamily31 (p : ℤ) :=
  ∀ (i j : Bool) (q : ℤ), (M.literalPolyJetArrows31 S h i j N).X q →ₗ[RelativeJetRing k N]
    (M.literalPolyJetArrows31 S h i j N).X (p + q)

/-- The same q+1 component, with its codomain reassociated. -/
def literalPolyJetHochUnaryNext31 (p : ℤ) (F : M.literalPolyJetHochUnaryFamily31 S h N p)
    (i j : Bool) (q : ℤ) :
    (M.literalPolyJetArrows31 S h i j N).X (q + 1) →ₗ[RelativeJetRing k N]
      (M.literalPolyJetArrows31 S h i j N).X (p + q + 1) :=
  cast (congrArg (fun r : ℤ => (M.literalPolyJetArrows31 S h i j N).X (q + 1) →ₗ[RelativeJetRing k N]
    (M.literalPolyJetArrows31 S h i j N).X r) (add_assoc p q 1).symm) (F i j (q + 1))

/-- The original residual subtracts output d and uses the negative
singleton interior face with sign p+1. This is the actual mixed d at i→j. -/
def literalPolyJetHochUnaryInternal31 (p : ℤ) (F : M.literalPolyJetHochUnaryFamily31 S h N p)
    (i j : Bool) (q : ℤ) :
    (M.literalPolyJetArrows31 S h i j N).X q →ₗ[RelativeJetRing k N]
      (M.literalPolyJetArrows31 S h i j N).X (p + q + 1) :=
  let C := M.literalPolyJetArrows31 S h i j N
  -((C.d (p + q)).comp (F i j q)) -
    twist (p + 1) ((M.literalPolyJetHochUnaryNext31 S h N p F i j q).comp (C.d q))

theorem literalPolyJetHochUnaryInternal_apply31 (p : ℤ) (F : M.literalPolyJetHochUnaryFamily31 S h N p)
    (i j : Bool) (q : ℤ) (x : (M.literalPolyJetArrows31 S h i j N).X q) :
    M.literalPolyJetHochUnaryInternal31 S h N p F i j q x =
      -((M.literalPolyJetArrows31 S h i j N).d (p + q) (F i j q x)) -
        twist (p + 1) (M.literalPolyJetHochUnaryNext31 S h N p F i j q
          ((M.literalPolyJetArrows31 S h i j N).d q x)) := by
  by_cases e : (p + 1) % 2 = 0 <;> simp [literalPolyJetHochUnaryInternal31, twist, e]

theorem literalPolyJetHochUnaryInternal_reduce31 (p : ℤ) (F : M.literalPolyJetHochUnaryFamily31 S h N p)
    (i j : Bool) (q : ℤ) (x : (M.morphisms i j S h).X q) :
    M.literalPolyJetHochUnaryInternal31 S h N p F i j q
        (M.literalPolyJetReduce31 S h i j N q x) =
      -((M.literalPolyJetArrows31 S h i j N).d (p + q)
        (F i j q (M.literalPolyJetReduce31 S h i j N q x))) -
      twist (p + 1) (M.literalPolyJetHochUnaryNext31 S h N p F i j q
        (M.literalPolyJetReduce31 S h i j N (q + 1) ((M.morphisms i j S h).d q x))) := by
  rw [M.literalPolyJetHochUnaryInternal_apply31 S h N p F i j q,
    M.literalPolyJetD_reduce31 S h i j N q]

#print axioms literalPolyJetHochUnaryInternal_apply31
#print axioms literalPolyJetHochUnaryInternal_reduce31
end HigherReconstruction.Characteristic.K.Axis.Omission
