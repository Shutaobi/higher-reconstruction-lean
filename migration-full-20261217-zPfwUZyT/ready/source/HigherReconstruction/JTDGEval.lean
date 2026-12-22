import HigherReconstruction.JTMarked
import HigherReconstruction.JTSource

/-!
# The universal comparison is a map of ordinary dg algebras

The generator calculation extends through the actual quotient word span.
Here continuity hypotheses are not needed beyond the coefficient chart.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Joint
open HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open HigherReconstruction.PCTensor.Words
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open scoped TensorProduct Classical
universe u
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  {X : HigherReconstruction.HAdjoin.Data k Λ} {I : Ideal R} {S : Ordinary.PC k}

namespace Coeff
variable (c : Coeff I X S)
local notation "T" => Term k R (N R X)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

open Ordinary HigherReconstruction.HAdjoin
omit [Algebra k R] [IsScalarTower k R Λ]

theorem eval_grade {n : ℕ} {x : X.Q} (hx : x ∈ X.piece n) :
    c.eval x ∈ S.adjoin.gr.C (-(n:ℤ)) := by
  apply X.eval_homogeneous c.inj (generator S) c.left_h c.right_h
    (fun m => S.adjoin.gr.C (-(m:ℤ))) _ _ _ hx
  · intro i j a b ha hb
    change a*b∈S.adjoin.gr.C (-((j+i:ℕ):ℤ))
    rw [show -((j+i:ℕ):ℤ)= -(i:ℤ)+ -(j:ℤ) from by omega]
    exact S.adjoin.weight (i:= -(i:ℤ)) (j:= -(j:ℤ)) ha hb
  · intro a
    exact c.inj_grade a
  · exact gen_grade _

theorem eval_word {n : ℕ} (w : HigherReconstruction.HAdjoin.Word Λ n) :
    c.eval (X.d (X.word w)) = S.adjoin.gr.d (c.eval (X.word w)) := by
  have h0 : Discrete.parity k 0=1 := by rw [Discrete.parity];simp
  have hm : Discrete.parity k (-1)= -1 := by rw [Discrete.parity];simp
  induction w with
  | atom a =>
    rw [Data.word,X.d_i,map_zero,c.eval_i,c.diff_inj]
  | more a w ih =>
    have hp : c.inj a * generator S ∈ S.adjoin.gr.C (-1) := by
      simpa only [zero_add] using S.adjoin.weight (c.inj_grade a) (gen_grade S)
    rw [X.d_word_more,Data.word]
    simp only [map_sub,map_mul,c.eval_i,c.eval_h]
    rw [S.adjoin.deriv hp,S.adjoin.deriv (c.inj_grade a),c.diff_inj,
      c.diff_h,zero_mul,zero_add,h0,one_smul,hm,neg_one_smul,← ih,sub_eq_add_neg]

theorem eval_comm (x : X.Q) : c.eval (X.d x) = S.adjoin.gr.d (c.eval x) := by
  apply Submodule.iSup_induction X.piece
    (motive:=fun y => c.eval (X.d y) = S.adjoin.gr.d (c.eval y))
    (show x ∈ ⨆ i, X.piece i from by rw [X.piece_span];exact Submodule.mem_top)
  · intro n y hy
    refine Submodule.span_induction
      (p:=fun a _ => c.eval (X.d a) = S.adjoin.gr.d (c.eval a)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨w,rfl⟩;exact c.eval_word w
    · simp only [map_zero]
    · intro a b _ _ ha hb;simp only [map_add,ha,hb]
    · intro r a _ ha;simp only [map_smul,ha]
  · simp only [map_zero]
  · intro a b ha hb;simp only [map_add,ha,hb]

def dgMap : DG.Map (Source.dg X) S.adjoin where
  alg := c.eval
  degree := by
    intro i x hx
    change x∈Source.part X i at hx
    change c.eval x ∈ S.adjoin.gr.C i
    rcases le_or_gt i 0 with hi|hi
    · rw [Source.part,if_pos hi] at hx
      have e := c.eval_grade hx
      rwa [show -((-i).toNat:ℤ)=i from by omega] at e
    · rw [Source.positive X hi hx,map_zero]
      exact Submodule.zero_mem _
  comm := c.eval_comm

#print axioms eval_grade
#print axioms eval_comm
#print axioms dgMap
end Coeff
end HigherReconstruction.PCDual.Joint
