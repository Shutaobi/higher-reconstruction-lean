import HigherReconstruction.JTWord
import HigherReconstruction.JTMarked

/-!
# Evaluating ordinary prefixes and exposing the next slot

After multiplying the last coefficient by e and projecting to the
appropriate corner, the result is precisely the iterated pairing of
the one-sided word. The proof uses actual concatenation in the target.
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

def unpack (S : Ordinary.PC k) : S.adjoin.T →ₗ[k] S.data.first.Total :=
  (Ordinary.span S.data.pointed.bar).subtype

def encVal (q : ℕ) : T q →ₗ[k] S.data.first.Total :=
  (unpack S).comp (c.eval.toLinearMap.comp (enc R X q))

theorem encVal_apply (q : ℕ) (x : T q) :
    c.encVal q x = (c.eval (enc R X q x)).val := rfl

variable (hc : Function.Bijective (scalar R X))

include hc in
theorem m_r (r : R) :
    S.data.pointed.r.lift (S.data.pointed.mr (c.m r)) = c.E (scalar R X r).val :=
  (S.data.pointed.mr_lift _).trans (c.m_eval hc r)

theorem step (q : ℕ) (x : T q) (a : Λ) (z : S.data.first.At q)
    (hz : c.encVal q x = put q z) :
    (c.eval (enc R X q x * X.hc * X.i a)).val =
    S.data.pointed.products.prod (S.data.pointed.products.prod (put q z) S.data.pointed.h) (put 0 (c.E a)) := by
  rw [map_mul,map_mul,c.eval_i,c.eval_h]
  change S.data.pointed.products.prod (S.data.pointed.products.prod (c.encVal q x) S.data.pointed.h) (put 0 (c.E a)) = _
  rw [hz]
  rfl

include hc in
theorem first_rule (q : ℕ) (x : T q) :
    ∃ z : S.data.first.At q, c.encVal q x = put q z ∧
      (S.data.pointed.products.headCut q).mulTest z S.data.pointed.eL.e = c.first q x := by
  induction q with
  | zero =>
    refine ⟨c.E x.val,?_,?_⟩
    · rw [c.encVal_apply,enc_zero,c.eval_i];rfl
    · change S.data.pointed.products.dl.mulTest (c.E x.val) S.data.pointed.eL.e = c.l x
      rw [← c.l_eval]
      exact S.data.pointed.dl_lift (c.l x)
  | succ q ih =>
    induction x using TensorProduct.induction_on with
    | zero =>
      refine ⟨0,by rw [map_zero,map_zero],?_⟩
      rw [map_zero]
      have he := (S.data.pointed.products.headCut (q+1)).mul_add_left 0 0 S.data.pointed.eL.e
      rw [zero_add] at he
      exact add_left_cancel ((add_zero _).trans he).symm
    | add x y hx hy =>
      obtain ⟨v,hv,hv'⟩ := hx
      obtain ⟨w,hw,hw'⟩ := hy
      refine ⟨v+w,?_,?_⟩
      · rw [map_add,hv,hw,map_add]
      · rw [Arrow.mul_add_left,hv',hw',map_add]
    | tmul x r =>
      obtain ⟨z,hz,hz'⟩ := ih x
      refine ⟨PCDual.pairing (c.first q x) (S.data.pointed.mr (c.m r)),?_,?_⟩
      · rw [c.encVal_apply,enc_succ,c.step q x _ z hz,← c.m_r hc,
          S.data.pointed.complete_h,hz']
        rfl
      · rw [S.data.pointed.products.head_rule,S.data.pointed.rl_lift,c.first_pair]

#print axioms first_rule
end Coeff
end HigherReconstruction.PCDual.Joint
