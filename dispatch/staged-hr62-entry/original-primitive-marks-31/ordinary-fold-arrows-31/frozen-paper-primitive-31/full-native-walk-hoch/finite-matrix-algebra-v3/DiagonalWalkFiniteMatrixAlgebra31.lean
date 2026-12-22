import HigherReconstruction.DiagonalWalkFiniteMatrixLaws31

/-! The actual finite matrix dg algebra, with its literal diagonal
family as the unit, over the original dg Table. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalWeights
open scoped BigOperators
universe u v w
variable {k : Type u} [Field k] {S : Type w} [Fintype S] [DecidableEq S]
variable (L : Table.{u,v,w} k S)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 125000

def matrixDiag31 {p : ℤ} (f : ∀ a : S, (L.hom a a).X p) : MatrixDegree31 L p :=
  fun x y => if h : x=y then h ▸ f x else 0

omit [Fintype S] in
theorem matrixDiag31_self {p : ℤ} (f : ∀ a : S, (L.hom a a).X p) (x : S) :
    matrixDiag31 L f x x = f x := by simp [matrixDiag31]

omit [Fintype S] in
theorem matrixDiag31_off {p : ℤ} (f : ∀ a : S, (L.hom a a).X p) {x y : S} (h : x≠y) :
    matrixDiag31 L f x y = 0 := by simp [matrixDiag31,h]

def matrixId31 : MatrixDegree31 L 0 := matrixDiag31 L L.id

omit [Fintype S] in
theorem matrixId31_closed : matrixD31 L 0 (matrixId31 L) = 0 := by
  funext x y
  by_cases h : x=y
  · subst y
    rw [matrixD31_apply,matrixId31,matrixDiag31_self]
    exact L.closed x
  · rw [matrixD31_apply,matrixId31,matrixDiag31_off L _ h,map_zero]
    rfl

theorem matrixId31_left {p : ℤ} (f : MatrixDegree31 L p) :
    matrixMul31 L (zero_add p) (matrixId31 L) f = f := by
  funext x z
  rw [matrixMul31_apply,Finset.sum_eq_single z]
  · rw [matrixId31,matrixDiag31_self]
    exact (L.unit (f x z)).1
  · intro a _ ha
    rw [matrixId31,matrixDiag31_off L _ ha,map_zero,LinearMap.zero_apply]
  · simp

theorem matrixId31_right {p : ℤ} (f : MatrixDegree31 L p) :
    matrixMul31 L (add_zero p) f (matrixId31 L) = f := by
  funext x z
  rw [matrixMul31_apply,Finset.sum_eq_single x]
  · rw [matrixId31,matrixDiag31_self]
    exact (L.unit (f x z)).2
  · intro a _ ha
    rw [matrixId31,matrixDiag31_off L _ (Ne.symm ha),map_zero]
  · simp

def matrixAlgebra31 : DiagonalDGA.Algebra.{u,max v w} k where
  c := matrixComplex31 L
  u := matrixId31 L
  m := matrixMul31 L
  du := matrixId31_closed L
  unit := fun f => ⟨matrixId31_left L f,matrixId31_right L f⟩
  assoc := matrixAssoc31 L
  leibniz := matrixLeibniz31 L

#print axioms matrixDiag31_self
#print axioms matrixId31_closed
#print axioms matrixId31_left
#print axioms matrixId31_right
#print axioms matrixAlgebra31
end HigherReconstruction.PointRecovery.Morita.Table
end
