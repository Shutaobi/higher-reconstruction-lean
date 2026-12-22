import HigherReconstruction.DiagonalBRTVEntryFormula
import HigherReconstruction.DiagonalBRTVEntryModel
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

/-- Second summand has the opposite parity. -/
def double (s : Shape) : Shape :=
  ⟨s.idx ⊕ s.idx,Sum.elim s.w (fun i => s.w i+1)⟩

def block (y w : C) {J : Type} [DecidableEq J] (x : Matrix J J C) :
    Matrix (J ⊕ J) (J ⊕ J) C :=
  fromBlocks x (y • (1 : Matrix J J C)) (w • (1 : Matrix J J C)) (-x)

theorem block_square (y w : C) {J : Type} [Fintype J] [DecidableEq J]
    (x : Matrix J J C) {g : C} (h : x*x = g • (1 : Matrix J J C)) :
    block y w x * block y w x = (g+y*w) • (1 : Matrix (J ⊕ J) (J ⊕ J) C) := by
  rw [block,fromBlocks_multiply]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.neg_mul,
    Matrix.mul_neg,neg_neg,smul_neg,h,smul_smul,add_neg_cancel,show w*y=y*w by rw [mul_comm w y],
    add_comm ((y*w) • (1 : Matrix J J C)),← add_smul]
  rw [← fromBlocks_one,fromBlocks_smul,smul_zero]

variable (ρ : A →+* C) (y w : C)

theorem block_odd {s : Shape} (x : Matrix s.idx s.idx A)
    (h : x ∈ s.entries s A 1) :
    block y w (x.map ρ) ∈ (double s).entries (double s) C 1 := by
  rw [Shape.parity] at h ⊢
  rintro (i|i) (j|j) e
  · change (1+s.w i)%2 ≠ s.w j%2 at e
    rw [block,fromBlocks_apply₁₁,Matrix.map_apply,h i j e,map_zero]
  · change (1+s.w i)%2 ≠ (s.w j+1)%2 at e
    rw [block,fromBlocks_apply₁₂,Matrix.smul_apply,Matrix.one_apply,
      if_neg (show i≠j by intro h;subst i;omega),smul_zero]
  · change (1+(s.w i+1))%2 ≠ s.w j%2 at e
    rw [block,fromBlocks_apply₂₁,Matrix.smul_apply,Matrix.one_apply,
      if_neg (show i≠j by intro h;subst i;omega),smul_zero]
  · change (1+(s.w i+1))%2 ≠ (s.w j+1)%2 at e
    rw [block,fromBlocks_apply₂₂,Matrix.neg_apply,Matrix.map_apply,h i j (by omega),
      map_zero,neg_zero]

theorem square_map (Q : Factor A f) :
    (Q.D.map ρ) * (Q.D.map ρ) = ρ f • (1 : Matrix Q.size.idx Q.size.idx C) := by
  rw [← Matrix.map_mul, Q.square]
  ext i j
  rw [Matrix.map_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply,
      Matrix.one_apply,smul_eq_mul,smul_eq_mul,map_mul]
  split <;> simp

theorem double_one (s : Shape) :
    (1 : Matrix (double s).idx (double s).idx C) =
      (1 : Matrix (s.idx ⊕ s.idx) (s.idx ⊕ s.idx) C) := by
  have he : (inferInstance : DecidableEq (double s).idx) =
      (inferInstance : DecidableEq (s.idx ⊕ s.idx)) := Subsingleton.elim _ _
  exact congrArg (fun D : DecidableEq (double s).idx =>
    (@Matrix.one (double s).idx C D _ _).one) he

/-- Matrix factorization of ρ f + y w. This already makes sense
over arbitrary commutative coefficient rings. -/
def tensor (Q : Factor A f) : Factor C (ρ f + y*w) where
  size := double Q.size
  D := block y w (Q.D.map ρ)
  odd := block_odd ρ y w Q.D Q.odd
  square := by rw [double_one];exact block_square y w _ (square_map ρ Q)

#print axioms block_square
#print axioms tensor

end Knorrer
end Z2
end HigherReconstruction.PointRecovery.Morita
end
