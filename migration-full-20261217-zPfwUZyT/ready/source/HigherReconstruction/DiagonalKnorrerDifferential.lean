import HigherReconstruction.DiagonalKnorrerMap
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

namespace Knorrer
open Matrix
open scoped Classical
set_option maxRecDepth 4300
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000
variable {A C : Type v} [CommRing A] [CommRing C]
    {s t d : Shape} {f : A} {m r : ℤ}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ρ : A →+* C) (y w : C)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem sign_map (n : ℤ) (x : Matrix J I A) :
    (twist n x).map ρ = twist n (x.map ρ) := by
  unfold twist
  split
  · rfl
  · ext a b
    rw [Matrix.map_apply,Matrix.neg_apply,Matrix.neg_apply,Matrix.map_apply,map_neg]

theorem lift_d (n : ℤ) (L : Matrix J J A) (R : Matrix I I A) (x : Matrix J I A) :
    lift ρ (n+1) (L*x-twist n (x*R)) =
      block y w (L.map ρ) * lift ρ n x - twist n (lift ρ n x * block y w (R.map ρ)) := by
  rw [lift,lift,block,block,twist_succ, Matrix.map_sub _ (map_sub ρ),
    sign_map,Matrix.map_mul,Matrix.map_mul]
  unfold twist
  split <;>
    simp only [fromBlocks_multiply,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,smul_zero,smul_neg,
      zero_add,add_zero,neg_zero,neg_neg,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,
      add_neg_cancel,neg_add_cancel]
  congr 1
  abel

#print axioms lift_d

end Knorrer
end Z2
end HigherReconstruction.PointRecovery.Morita
end
