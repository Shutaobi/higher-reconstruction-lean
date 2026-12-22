import HigherReconstruction.DiagonalBRTVRead
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

theorem mul (e : n+m=r) (x : Ar V W n) (y : Ar U V m) :
    matrix (op e x y) = matrix x * matrix y := by
  classical
  have aux {a : ℤ} {L N : Probe A p} (z : Ar L N a) :
      matrix z = (LinearMap.toMatrix L.frame.b N.frame.b z.val).map (evalOne A).toRingHom := by
    ext i j
    rw [Matrix.map_apply,LinearMap.toMatrix_apply,value]
    rfl
  rw [aux,aux,aux]
  change (LinearMap.toMatrix U.frame.b W.frame.b (x.val.comp y.val)).map (evalOne A).toRingHom = _
  rw [LinearMap.toMatrix_comp U.frame.b V.frame.b W.frame.b,Matrix.map_mul]

theorem identity (U : Probe A p) [DecidableEq U.frame.idx] :
    matrix (idP U) = 1 := by
  ext a b
  rw [value,Matrix.one_apply]
  change evalOne A (U.frame.b.repr (U.frame.b b) a) = _
  rw [Module.Basis.repr_self,Finsupp.single_apply]
  by_cases h : a = b
  · subst a;simp
  · rw [if_neg h,if_neg (Ne.symm h),map_zero]

theorem minus (x y : Ar U V n) : matrix (x-y) = matrix x-matrix y :=
  congrArg Subtype.val ((read U V n).map_sub x y)

theorem sign (i : ℤ) (x : Ar U V n) : matrix (twist i x) = twist i (matrix x) := by
  unfold twist
  split
  · rfl
  · exact congrArg Subtype.val ((read U V n).map_neg x)

def odd (U : Probe A p) : Ar U U 1 := ⟨U.obj.D,U.obj.homogeneous⟩

theorem formula (x : Ar U V n) :
    (H U V).d n x =
      op (show 1+n=n+1 by omega) (odd V) x -
        twist n (op rfl x (odd U)) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  rw [hom_apply]
  unfold twist
  split <;> rfl

theorem differential (x : Ar U V n) :
    matrix ((H U V).d n x) =
      matrix (odd V) * matrix x - twist n (matrix x * matrix (odd U)) := by
  rw [formula,minus,sign,mul,mul]

#print axioms mul
#print axioms identity
#print axioms differential

end Z2
end HigherReconstruction.PointRecovery.Morita
end
