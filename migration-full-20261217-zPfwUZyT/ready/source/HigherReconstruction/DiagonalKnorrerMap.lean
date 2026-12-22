import HigherReconstruction.DiagonalKnorrerObject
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

variable {I J K : Type} (ρ : A →+* C)

/-- Tensor morphism: odd maps get a minus on the second summand. -/
def lift (n : ℤ) (x : Matrix J I A) : Matrix (J ⊕ J) (I ⊕ I) C :=
  fromBlocks (x.map ρ) 0 0 (twist n (x.map ρ))

theorem lift_grade (x : Matrix t.idx s.idx A) (h : x ∈ s.entries t A n) :
    lift ρ n x ∈ (double s).entries (double t) C n := by
  rw [Shape.parity] at h ⊢
  rintro (i|i) (j|j) e
  · rw [lift,fromBlocks_apply₁₁,Matrix.map_apply,h i j e,map_zero]
  · rfl
  · rfl
  · change (n+(t.w i+1))%2 ≠ (s.w j+1)%2 at e
    rw [lift,fromBlocks_apply₂₂,twist]
    split
    · rw [Matrix.map_apply,h i j (by omega),map_zero]
    · rw [Matrix.neg_apply,Matrix.map_apply,h i j (by omega),map_zero,neg_zero]

theorem lift_add (n : ℤ) (x z : Matrix J I A) :
    lift ρ n (x+z) = lift ρ n x + lift ρ n z := by
  rw [lift,lift,lift,Matrix.map_add _ (map_add ρ),fromBlocks_add,
    zero_add,twist,twist,twist]
  split <;> simp only [neg_add]

theorem map_scale (a : A) (x : Matrix J I A) :
    (a • x).map ρ = ρ a • x.map ρ := by
  ext i j
  rw [Matrix.map_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,
    smul_eq_mul,map_mul]

theorem lift_scale (n : ℤ) (a : A) (x : Matrix J I A) :
    lift ρ n (a • x) = ρ a • lift ρ n x := by
  rw [lift,lift,map_scale,fromBlocks_smul,smul_zero,twist,twist]
  split <;> simp only [smul_neg]

theorem lift_one [DecidableEq I] : lift ρ 0 (1 : Matrix I I A) = 1 := by
  rw [lift,Matrix.map_one _ (map_zero ρ) (map_one ρ),twist,if_pos (by decide),fromBlocks_one]

theorem lift_mul [Fintype J] (h : n+m=r) (x : Matrix K J A) (z : Matrix J I A) :
    lift ρ r (x*z) = lift ρ n x * lift ρ m z := by
  rw [lift,lift,lift,Matrix.map_mul,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
  suffices twist r (x.map ρ * z.map ρ) = twist n (x.map ρ) * twist m (z.map ρ) by rw [this]
  unfold twist
  split_ifs <;> first | omega | simp [Matrix.neg_mul,Matrix.mul_neg]

#print axioms lift_grade
#print axioms lift_mul

end Knorrer
end Z2
end HigherReconstruction.PointRecovery.Morita
end
