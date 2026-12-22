import HigherReconstruction.DiagonalTargetPoint
import HigherReconstruction.LaurentEvaluateOne
noncomputable section
namespace HigherReconstruction.PointRecovery.Fibre
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

/-- Forget the Laurent parameter only on a _fixed homogeneous piece_.
Each surviving matrix entry has a unique allowed exponent. -/
def atOne (k I : Type*) [Field k] : Periodic (R k I) →+* k :=
  constantCoeff.comp (evalOne (R k I)).toRingHom

theorem at_one (n : ℤ) (a : R k I) :
    atOne k I (AddMonoidAlgebra.single n a) = constantCoeff a :=
  congrArg (fun z : R k I => constantCoeff z) (evalOne_single _ _ _)

def read (x : (Maps U V).X n) : Matrix V.frame.idx U.frame.idx k :=
  Matrix.of fun i j => atOne k I (V.frame.b.repr (x.val (U.frame.b j)) i)

theorem value (x : (Maps U V).X n) (i : V.frame.idx) (j : U.frame.idx) :
    read x i j = atOne k I (V.frame.b.repr (x.val (U.frame.b j)) i) := rfl

theorem mul (e : n+m=r) (x : (Maps U V).X m) (y : (Maps V L).X n) :
    read (product e x y) = read y * read x := by
  classical
  have aux {a : ℤ} {W Z : Probe (R k I) p} (x : (Maps W Z).X a) :
      read x = (LinearMap.toMatrix W.frame.b Z.frame.b x.val).map (atOne k I) := by
    ext i j
    rw [Matrix.map_apply,LinearMap.toMatrix_apply,value]
  rw [aux,aux,aux]
  change (LinearMap.toMatrix U.frame.b L.frame.b (y.val.comp x.val)).map (atOne k I) = _
  rw [LinearMap.toMatrix_comp U.frame.b V.frame.b L.frame.b,Matrix.map_mul]

theorem sub (x y : (Maps U V).X n) :
    read (x-y) = read x - read y := by
  ext i j
  rw [value,Submodule.coe_sub,LinearMap.sub_apply,map_sub,Finsupp.sub_apply,map_sub]
  rfl

theorem add (x y : (Maps U V).X n) :
    read (x+y) = read x + read y := by
  ext i j
  rw [value,Submodule.coe_add,LinearMap.add_apply,map_add,Finsupp.add_apply,map_add]
  rfl

theorem identity (U : Probe (R k I) p) [DecidableEq U.frame.idx] :
    read (idMap U) = 1 := by
  ext i j
  rw [value,Matrix.one_apply]
  change atOne k I (U.frame.b.repr (U.frame.b j) i) = _
  rw [Module.Basis.repr_self,Finsupp.single_apply]
  by_cases h : i = j
  · subst i; simp
  · rw [if_neg h,if_neg (Ne.symm h),map_zero]

theorem mono (x : (Maps U V).X n) (i : V.frame.idx) (j : U.frame.idx) :
    Mono (n+V.frame.w i-U.frame.w j) (V.frame.b.repr (x.val (U.frame.b j)) i) := by
  have h : rect U.frame.b U.frame.w V.frame.b V.frame.w n x.val :=
    (SetLike.ext_iff.mp (parts U.frame V.frame n) x.val).mp x.property
  exact h i j

theorem odd_zero (x : (Maps U V).X n) (i : V.frame.idx) (j : U.frame.idx)
    (h : 2*((n+V.frame.w i-U.frame.w j)/2) ≠ n+V.frame.w i-U.frame.w j) :
    read x i j = 0 := by
  rw [value,(mono x i j).odd_zero h,map_zero]

#print axioms mul
#print axioms identity
#print axioms odd_zero
end HigherReconstruction.PointRecovery.Fibre
end
