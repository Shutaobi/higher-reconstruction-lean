import HigherReconstruction.PCFinished
import HigherReconstruction.PCOrdinaryLaws

/-!
# The jointly continuous completed multiplication and its finite tests

At a fixed level a completed product is computed by concatenating
any two ordinary lifts and multiplying adjacent coefficients. We prove
that these tests are exact, independent of lifts and sufficient to
establish equalities in the separated completed terms.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HigherReconstruction.HAdjoin
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
open HigherReconstruction.CompletedBarFiniteAdic
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) {Λ : Type u}
  [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  (X : Data k Λ)

local notation "T" => Term k R (N R X)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1800000

variable (I : Ideal R) [IsAdicComplete I Λ]
local notation "F" => Finished R X I

variable (hc : Function.Bijective (scalar R X))
local notation "V" => view R X I
local notation "P" => product R X hc

theorem respects (n m : ℕ) :
    View.Respects (V n) (V m) (V (n+m)) (fun x y => P n m x y) := by
  intro j a b x y ha hb
  rw [out_eq,out_eq] at ha hb ⊢
  exact product_congr R X I j hc n m ha hb

def multiply (n m : ℕ) : F n → F m → F (n+m) :=
  View.extend (V n) (V m) (V (n+m)) _ (respects R X I hc n m)

local notation "μ" => multiply R X I hc

theorem multiply_put (n m : ℕ) (x : W n) (y : W m) :
    μ n m ((V n).put x) ((V m).put y) = (V (n+m)).put (P n m x y) :=
  View.extend_put _ _ _ _ (respects R X I hc n m) x y

theorem multiply_continuous (n m : ℕ) :
    letI := topology R X I n
    letI := topology R X I m
    @Continuous (F n × F m) (F (n+m)) inferInstance (topology R X I (n+m))
      (fun z => μ n m z.1 z.2) :=
  View.extend_continuous _ _ _ _ (respects R X I hc n m)

def Matches (j : ℕ) {n : ℕ} (v : F n) (x : W n) : Prop :=
  (V n).out j v = (V n).out j ((V n).put x)

local notation "L" => Matches R X I

theorem test {n : ℕ} {x y : F n}
    (h : ∀ j, ∃ z, L j x z ∧ L j y z) : x = y := by
  apply (V n).ext
  intro j
  obtain ⟨z,hx,hy⟩ := h j
  exact hx.trans hy.symm

theorem lift (j : ℕ) {n : ℕ} (v : F n) : ∃ x, L j v x := by
  obtain ⟨x,hx⟩ := (V n).onto j ((V n).out j v)
  exact ⟨x,hx.symm⟩

theorem lift_zero (j : ℕ) (a : Λ) : L j (n:=0) a a := rfl

theorem lift_add {j n : ℕ} {u v : F n} {x y : W n} (hx : L j u x) (hy : L j v y) :
    L j (u+v) (x+y) := by
  unfold Matches at *
  rw [out_add,hx,hy,out_eq,out_eq,out_eq,map_add]

theorem lift_smul {j n : ℕ} {u : F n} {x : W n} (c : k) (hx : L j u x) :
    L j (c • u) (c • x) := by
  unfold Matches at *
  rw [out_smul,hx,out_eq,out_eq,map_smul]

theorem lift_reindex {j n m : ℕ} {u : F n} {x : W n} (e : n = m) (hx : L j u x) :
    L j (reindex F e u) (reindex W e x) := by
  cases e
  exact hx

theorem lift_multiply {j n m : ℕ} {u : F n} {v : F m} {x : W n} {y : W m}
    (hx : L j u x) (hy : L j v y) :
    L j (μ n m u v) (P n m x y) := by
  exact (View.extend_out _ _ _ _ (respects R X I hc n m) u v j).trans
    (View.approx_finite _ _ _ _ (respects R X I hc n m) j u v x y hx hy)

theorem lift_d {j n : ℕ} {u : F (n+1)} {x : W (n+1)} (hx : L j u x) :
    L j (completedD R X I n u) (ordinaryD R X n x) := by
  unfold Matches at *
  refine (out_d R X I n j hx).trans ?_
  apply congrArg ((V n).out j)
  exact (congrArg (completedD R X I n) (put_eq R X I (n+1) x)).trans
    (((map R X I).comm n x).symm.trans (put_eq R X I n (ordinaryD R X n x)).symm)

#print axioms respects
#print axioms multiply_put
#print axioms multiply_continuous
#print axioms lift_multiply
#print axioms lift_d
end HigherReconstruction.PCTensor.Words
