import HigherReconstruction.PaperJoins.Sec033ActualCanonicalNativeKoszulPeriodDG
import HigherReconstruction.PeifferCountNatural
import HigherReconstruction.PeifferCountOperator

/-! The actual parity-folded Koszul DG operations commute with coefficient
embeddings, including the literal u^-1 used in the odd differential
and the odd-odd product. This is the essential new algebraic leaf for
the original arbitrary-field *marked* coefficient packet; the older
unmarked packet alone does not preserve the fixed period. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open scoped Classical
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] {I : Type w} [Fintype I]
set_option maxHeartbeats 1050000
set_option maxRecDepth 4000

def periodScalePair33 (s : ℤ) (x : Square.Flat k I) : Square.Flat k I :=
  (uPow k I s • x.1,uPow k I s • x.2)

omit [Fintype I] in
private theorem scalarChange_uPow33 (ι : k→+* K) (s : ℤ) :
    periods ι I (uPow k I s)=uPow K I s := by
  rw [uPow,uPow,single,map_one]

theorem flat_periodScalePair33 (ι : k→+* K) (s : ℤ) (x : Square.Flat k I) :
    flat ι I (periodScalePair33 s x)=periodScalePair33 s (flat ι I x) := by
  change (endom ι I (uPow k I s • x.1),endom ι I (uPow k I s • x.2))=
    (uPow K I s • endom ι I x.1,uPow K I s • endom ι I x.2)
  simp only [endom,change_smul,scalarChange_uPow33]

omit [Fintype I] in
theorem periodScalePair_inv33 (x : Square.Flat k I) :
    periodScalePair33 (-1) (periodScalePair33 1 x)=x := by
  have h : uPow k I (-1)*uPow k I 1=1 := by
    rw [mul_comm]
    exact u_cancel k I
  exact Prod.ext (by change _ • (_ • x.1)=x.1;rw [smul_smul,h,one_smul])
    (by change _ • (_ • x.2)=x.2;rw [smul_smul,h,one_smul])

def foldedFlatDiff33 (b : I→P k I) (a : Bool) (x : Square.Flat k I) : Square.Flat k I :=
  if a then periodScalePair33 (-1) (Square.diff b x) else Square.diff b x

def foldedFlatProduct33 (a b : Bool) (x y : Square.Flat k I) : Square.Flat k I :=
  if a && b then periodScalePair33 (-1) (Square.product x y) else Square.product x y

theorem foldedFlatDiff_change33 (ι : k→+* K) (b : I→P k I) (a : Bool) (x : Square.Flat k I) :
    flat ι I (foldedFlatDiff33 b a x)=foldedFlatDiff33 (columns ι b) a (flat ι I x) := by
  cases a
  · exact flat_diff ι b x
  · change flat ι I (periodScalePair33 (-1) (Square.diff b x))=_
    rw [flat_periodScalePair33,flat_diff]
    rfl

theorem foldedFlatProduct_change33 (ι : k→+* K) (a b : Bool) (x y : Square.Flat k I) :
    flat ι I (foldedFlatProduct33 a b x y)=foldedFlatProduct33 a b (flat ι I x) (flat ι I y) := by
  cases a <;> cases b
  · exact flat_product ι x y
  · exact flat_product ι x y
  · exact flat_product ι x y
  · change flat ι I (periodScalePair33 (-1) (Square.product x y))=_
    rw [flat_periodScalePair33,flat_product]
    rfl

section Actual
variable [DecidableEq I] (b : I→P k I) (e : Bool)

private theorem into_nativeUp33 (n : ℤ) (x : (model b e).c.X n) :
    into b e (n+2) (nativeDegreeTwoUp33 b e n x)=periodScalePair33 1 (into b e n x) := by
  exact nativeDegreeTwoUp_flat33 b e n x

private theorem into_nativeDown33 (n : ℤ) (x : (model b e).c.X (n+2)) :
    into b e n ((nativeDegreeTwoUp33 b e n).symm x)=periodScalePair33 (-1) (into b e (n+2) x) := by
  have h := into_nativeUp33 b e n ((nativeDegreeTwoUp33 b e n).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h,periodScalePair_inv33]

theorem into_foldedActualDiff33 (a : Bool) (x : (model b e).c.X (foldDegree33 a)) :
    into b e (foldDegree33 (!a)) (actualFoldDiff33 (nativeActualPeriodicDG33 b e) a x)=
      foldedFlatDiff33 b a (into b e (foldDegree33 a) x) := by
  cases a
  · exact into_diff b x
  · change into b e 0 ((nativeDegreeTwoUp33 b e 0).symm ((model b e).c.d 1 x))=
      periodScalePair33 (-1) (Square.diff b (into b e 1 x))
    rw [into_nativeDown33]
    exact congrArg (periodScalePair33 (-1)) (into_diff b (e:=e) (n:=1) x)

theorem into_foldedActualProduct33 (a c : Bool) (x : (model b e).c.X (foldDegree33 a))
    (y : (model b e).c.X (foldDegree33 c)) :
    into b e (foldDegree33 (foldParitySum33 a c))
      (actualFoldMul33 (nativeActualPeriodicDG33 b e) a c x y)=
      foldedFlatProduct33 a c (into b e (foldDegree33 a) x) (into b e (foldDegree33 c) y) := by
  cases a <;> cases c
  · exact into_mul b rfl x y
  · exact into_mul b rfl x y
  · exact into_mul b rfl x y
  · change into b e 0 ((nativeDegreeTwoUp33 b e 0).symm ((model b e).m rfl x y))=
      periodScalePair33 (-1) (Square.product (into b e 1 x) (into b e 1 y))
    rw [into_nativeDown33]
    exact congrArg (periodScalePair33 (-1)) (into_mul b (e:=e) (p:=1) (q:=1) (n:=2) rfl x y)
end Actual

#print axioms flat_periodScalePair33
#print axioms foldedFlatDiff_change33
#print axioms foldedFlatProduct_change33
#print axioms into_foldedActualDiff33
#print axioms into_foldedActualProduct33
end HigherReconstruction.ContactDescent.Small
