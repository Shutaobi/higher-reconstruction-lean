import HigherReconstruction.DiagonalKnorrerGauge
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

variable (ρ : A →+* C) (y w : C)

/-- Relative to old parity components, the odd→even matrix has
blocks [Φ,−y;w,Ψ], and the even→odd matrix [Ψ,y;−w,Φ]. -/
def printed (s : Shape) (D : Matrix s.idx s.idx C) :=
  fromBlocks D (y • parity s) (w • parity s) D

theorem grade_map {x : Matrix t.idx s.idx A} (h : x ∈ s.entries t A n) :
    x.map ρ ∈ s.entries t C n := by
  rw [Shape.parity] at h ⊢
  intro a b e
  rw [Matrix.map_apply,h _ _ e,map_zero]

theorem conjugate (x : Matrix s.idx s.idx C) (h : x ∈ s.entries s C 1) :
    gauge s * block y w x * gauge s = printed y w s x := by
  have h' := parity_both _ h
  rw [twist,if_neg (by decide)] at h'
  rw [gauge,block,fromBlocks_multiply,fromBlocks_multiply,printed]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,
    zero_add,add_zero,Matrix.smul_mul,Matrix.mul_smul,smul_zero,h']

theorem conjugate_map (x : Matrix t.idx s.idx A) (e : x ∈ s.entries t A n) :
    gauge t * lift ρ n x * gauge s = fromBlocks (x.map ρ) 0 0 (x.map ρ) := by
  rw [gauge,gauge,lift,fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,
    zero_add,add_zero,parity_both _ (grade_map ρ e)]

theorem printed_odd (x : Matrix s.idx s.idx C) (h : x ∈ s.entries s C 1) :
    printed y w s x ∈ (double s).entries (double s) C 1 := by
  rw [Shape.parity] at h ⊢
  rintro (i|i) (j|j) e
  · exact h i j e
  · change (1+s.w i)%2 ≠ (s.w j+1)%2 at e
    rw [printed,fromBlocks_apply₁₂,Matrix.smul_apply,parity,Matrix.diagonal_apply,
      if_neg (show i≠j by intro h;subst i;omega),smul_zero]
  · change (1+(s.w i+1))%2 ≠ s.w j%2 at e
    rw [printed,fromBlocks_apply₂₁,Matrix.smul_apply,parity,Matrix.diagonal_apply,
      if_neg (show i≠j by intro h;subst i;omega),smul_zero]
  · change (1+(s.w i+1))%2 ≠ (s.w j+1)%2 at e
    exact h i j (by omega)

#print axioms conjugate
#print axioms conjugate_map
#print axioms printed_odd

end Knorrer
end Z2
end HigherReconstruction.PointRecovery.Morita
end
