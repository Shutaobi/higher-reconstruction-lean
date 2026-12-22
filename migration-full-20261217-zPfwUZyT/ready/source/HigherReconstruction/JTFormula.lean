import HigherReconstruction.JTPrefix
import HigherReconstruction.JTDGEval
import HigherReconstruction.JTFinished
import HigherReconstruction.JTGrade

/-!
# Agreement of the universal algebra map with simultaneous completion

On every weight this is a commutative square with the normal-coordinate
map of §6.1, not just agreement on Λ, h, or cohomology.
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

open Pieces.Products
variable (hc : Function.Bijective (scalar R X))

include hc in
theorem evaluate_word (n : ℕ) (x : W n) :
    unpack S (c.eval (encode R X n x)) = put (P:=S.data.first) n (c.word n x) := by
  cases n with
  | zero =>
    rw [encode_zero,c.eval_i];rfl
  | succ q =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      obtain ⟨z,hz,hz'⟩ := c.first_rule hc q x
      have hr : S.data.pointed.r.lift (c.r y) = c.E y.val := c.r_eval y
      change (c.eval (encode R X (q+1) (x⊗ₜ[k]y))).val = _
      rw [encode_succ,c.step q x _ z hz,← hr,S.data.pointed.complete_h,hz',c.word_pair]
      rfl

variable [IsAdicComplete I Λ]
local notation "F" => Finished R X I

def pack (n : ℕ) : F n →ₗ[k] S.adjoin.T :=
  (Single.embed S.data.pointed S.unit c.all_zero n).comp (c.chart hc n).toLinearMap

theorem pack_val (n : ℕ) (x : F n) :
    unpack S (c.pack hc n x) = put (P:=S.data.first) n (c.chart hc n x) := rfl

theorem pack_grade (n : ℕ) (x : F n) :
    c.pack hc n x ∈ S.adjoin.gr.C (-(n:ℤ)) :=
  Single.grade S.data.pointed S.unit c.all_zero n _

theorem pack_injective (n : ℕ) : Function.Injective (c.pack hc n) :=
  (Single.injective S.data.pointed S.unit c.all_zero n).comp (c.chart hc n).injective

theorem pack_onto (n : ℕ) {x : S.adjoin.T} (hx : x ∈ S.adjoin.gr.C (-(n:ℤ))) :
    ∃ v, c.pack hc n v=x := by
  obtain ⟨v,hv⟩ := (c.chart hc n).surjective (x.val n)
  refine ⟨v,?_⟩
  change Single.embed S.data.pointed S.unit c.all_zero n (c.chart hc n v) = x
  rw [hv]
  exact Single.unique S.data.pointed S.unit c.all_zero n hx

theorem square (n : ℕ) (x : Weight X n) :
    c.eval x.val = c.pack hc n ((wordMap R X hc I).f n x) := by
  obtain ⟨w,rfl⟩ := (normal R X hc n).surjective x
  rw [normal_val,wordMap_normal]
  apply Subtype.ext
  change unpack S (c.eval (encode R X n w)) = unpack S (c.pack hc n _)
  rw [c.pack_val,c.chart_map,c.evaluate_word hc]

#print axioms square
#print axioms pack_injective
#print axioms pack_onto
end Coeff
end HigherReconstruction.PCDual.Joint
