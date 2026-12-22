import HigherReconstruction.DiagonalBRTVMatrixArrow
import HigherReconstruction.DiagonalBRTVFiniteMF

/-! Literal row grafting in the same standard cone. The two row
operations keep both original factors and their exact matrix
products visible. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u
variable {A : Type u} [CommRing A] {X Y U V : Type}

def literalConeRawRowJoin31 (a : Matrix Y U A) (b : Matrix X U A) : Matrix (Y⊕X) U A :=
  Matrix.of (fun i j => Sum.elim (fun i => a i j) (fun i => b i j) i)

theorem literalConeRawRowJoin_add31 (a a' : Matrix Y U A) (b b' : Matrix X U A) :
    literalConeRawRowJoin31 (a+a') (b+b') =
      literalConeRawRowJoin31 a b+literalConeRawRowJoin31 a' b' := by
  ext i j
  cases i <;> rfl

theorem literalConeRawRowJoin_neg31 (a : Matrix Y U A) (b : Matrix X U A) :
    literalConeRawRowJoin31 (-a) (-b) = -literalConeRawRowJoin31 a b := by
  ext i j
  cases i <;> rfl

theorem literalConeRawRowJoin_oneMul31 [Fintype Y] [Fintype X]
    (dY : Matrix Y Y A) (g : Matrix Y X A) (dX : Matrix X X A)
    (a : Matrix Y U A) (b : Matrix X U A) :
    Matrix.fromBlocks dY g 0 (-dX) * literalConeRawRowJoin31 a b =
      literalConeRawRowJoin31 (dY*a+g*b) (-(dX*b)) := by
  ext i j
  cases i <;>
    simp [literalConeRawRowJoin31,Matrix.fromBlocks,Matrix.mul_apply,Fintype.sum_sum_type,Finset.sum_neg_distrib]

theorem literalConeRawRowJoin_mul31 [Fintype U] (a : Matrix Y U A) (b : Matrix X U A)
    (d : Matrix U V A) :
    literalConeRawRowJoin31 a b*d=literalConeRawRowJoin31 (a*d) (b*d) := by
  ext i j
  cases i <;> rfl

#print axioms literalConeRawRowJoin_add31
#print axioms literalConeRawRowJoin_neg31
#print axioms literalConeRawRowJoin_oneMul31
#print axioms literalConeRawRowJoin_mul31
end HigherReconstruction.PointRecovery.Morita.Z2
end
