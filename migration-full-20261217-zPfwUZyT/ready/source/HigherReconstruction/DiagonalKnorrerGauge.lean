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

/-- On the second summand change sign in the *new odd* component
(i.e. old even), not in the whole summand. -/
def parity (s : Shape) : Matrix s.idx s.idx C :=
  Matrix.diagonal (fun i => if s.w i % 2 = 0 then -1 else 1)

theorem parity_sq (s : Shape) : parity s * parity s = (1 : Matrix s.idx s.idx C) := by
  rw [parity,Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply,Matrix.one_apply]
  split_ifs <;> simp

theorem parity_hom (x : Matrix t.idx s.idx C) (e : x ∈ s.entries t C n) :
    parity t * x = twist n (x * parity s) := by
  rw [Shape.parity] at e
  ext i j
  by_cases h : (n+t.w i)%2 = s.w j%2
  · unfold twist
    split
    · rw [parity,parity,Matrix.diagonal_mul,Matrix.mul_diagonal]
      split_ifs <;> first | omega | simp
    · rw [parity,parity,Matrix.diagonal_mul,Matrix.neg_apply,Matrix.mul_diagonal]
      split_ifs <;> first | omega | simp
  · unfold twist
    rw [parity,parity,Matrix.diagonal_mul,e i j h,mul_zero]
    split
    · rw [Matrix.mul_diagonal,e i j h,zero_mul]
    · rw [Matrix.neg_apply,Matrix.mul_diagonal,e i j h,zero_mul,neg_zero]

theorem parity_both (x : Matrix t.idx s.idx C) (e : x ∈ s.entries t C n) :
    parity t * twist n x * parity s = x := by
  have h := parity_hom _ e
  unfold twist at h ⊢
  split at h <;> first | rw [if_pos ‹n%2=0›,h,Matrix.mul_assoc,parity_sq,Matrix.mul_one]
                        | rw [if_neg ‹¬n%2=0›,Matrix.mul_neg,h,neg_neg,
                            Matrix.mul_assoc,parity_sq,Matrix.mul_one]

def gauge (s : Shape) : Matrix (s.idx ⊕ s.idx) (s.idx ⊕ s.idx) C :=
  fromBlocks (1 : Matrix s.idx s.idx C) 0 0 (parity s)

theorem gauge_sq (s : Shape) : gauge s * gauge s = (1 : Matrix (s.idx ⊕ s.idx) (s.idx ⊕ s.idx) C) := by
  rw [gauge,fromBlocks_multiply,parity_sq]
  simp only [Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,fromBlocks_one]

theorem gauge_grade (s : Shape) :
    gauge s ∈ (double s).entries (double s) C 0 := by
  rw [Shape.parity]
  rintro (i|i) (j|j) h
  · change (0+s.w i)%2 ≠ s.w j%2 at h
    rw [gauge,fromBlocks_apply₁₁,Matrix.one_apply,if_neg (show i≠j by intro e;subst i;omega)]
  · rfl
  · rfl
  · change (0+(s.w i+1))%2 ≠ (s.w j+1)%2 at h
    rw [gauge,fromBlocks_apply₂₂,parity,Matrix.diagonal_apply,
      if_neg (show i≠j by intro e;subst i;omega)]

#print axioms gauge_sq
#print axioms gauge_grade
#print axioms parity_both

end Knorrer
end Z2
end HigherReconstruction.PointRecovery.Morita
end
