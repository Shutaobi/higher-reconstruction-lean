import HigherReconstruction.DiagonalBRTVMatrixDG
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

def coord (U : Probe A p) : U.space →ₗ[A] (U.frame.idx → A) where
  toFun x a := evalOne A (U.frame.b.repr x a)
  map_add' x y := by
    funext a
    rw [map_add,Finsupp.add_apply,map_add]
    rfl
  map_smul' c x := by
    funext a
    rw [← IsScalarTower.algebraMap_smul (Periodic A) c,map_smul,Finsupp.smul_apply,
      smul_eq_mul,map_mul,AlgHom.commutes]
    rfl

theorem coord_basis (v : U.obj.part n) (a : Fold.Row U n) :
    coord U v.val a.val = Fold.read U n v a := by
  change evalOne A (U.frame.b.repr v.val a.val) = _
  rw [(Fold.weight U n v a.val).pack,evalOne_single]
  rfl

theorem coord_injective (U : Probe A p) (n : ℤ) :
    Function.Injective ((coord U).domRestrict (U.obj.part n)) := by
  intro x y h
  apply Fold.injective
  funext a
  rw [← coord_basis,← coord_basis]
  exact congrFun h a.val

theorem action (x : Ar U V n) (v : U.space) :
    coord V (x.val v) = (matrix x).mulVec (coord U v) := by
  classical
  have e := LinearMap.toMatrix_mulVec_repr U.frame.b V.frame.b x.val v
  funext a
  change evalOne A (V.frame.b.repr (x.val v) a) = _
  rw [← congrFun e a]
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,LinearMap.toMatrix_apply,value]
  rfl

theorem coord_period (z : ℤ) (v : U.space) :
    coord U ((AddMonoidAlgebra.single z (1:A) : Periodic A) • v) = coord U v := by
  funext a
  change evalOne A (U.frame.b.repr (_ • v) a) = evalOne A (U.frame.b.repr v a)
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,evalOne_single,one_mul]

#print axioms coord_injective
#print axioms action
#print axioms coord_period

end Z2
end HigherReconstruction.PointRecovery.Morita
end
