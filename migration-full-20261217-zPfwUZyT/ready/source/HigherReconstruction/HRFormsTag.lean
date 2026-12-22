import HigherReconstruction.HRFormsGrade
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! The homogeneous pieces of the presented polynomial forms are an
internal direct sum. Tag each dt by one power of a new central variable.
Coefficient extraction splits the pieces, without an infinite-field
argument or an assumption about uniqueness of formal expressions. -/
noncomputable section
namespace HigherReconstruction.HRForms
open Polynomial
variable {k : Type} [Field k] {n : ℕ}
set_option maxHeartbeats 900000

def label (k : Type) [Field k] (i : Fin (n+1)) (b : Bool) : Polynomial (Forms k n) :=
  monomial (if b then 1 else 0) (x k i b)

theorem label_ok (k : Type) [Field k] (n : ℕ) : Admissible (label k (n:=n)) where
  tt i j := by simp only [label,monomial_mul_monomial,tt k i j]
  td i j := by
    change monomial 0 (x k i false) * monomial 1 (x k j true) =
      monomial 1 (x k j true) * monomial 0 (x k i false)
    rw [monomial_mul_monomial,monomial_mul_monomial,td k i j]
  dd i j := by simp only [label,monomial_mul_monomial,dd k i j,map_neg]
  sumT := by
    change ∑ i : Fin (n+1), monomial 0 (x k i false) = (1 : Polynomial (Forms k n))
    rw [← map_sum,sumT,Polynomial.monomial_zero_left,Polynomial.C_1]
  sumD := by
    change ∑ i : Fin (n+1), monomial 1 (x k i true) = (0 : Polynomial (Forms k n))
    rw [← map_sum,sumD,map_zero]

def tag (k : Type) [Field k] (n : ℕ) : Forms k n →ₐ[k] Polynomial (Forms k n) :=
  descend (label k) (label_ok k n)

variable {e : ℤ} {a : Forms k n}

theorem Hom.negative (ha : Hom e a) (h : e<0) : a=0 := by
  induction ha with
  | zero => rfl
  | scalar | time | form => omega
  | plus _ _ ih₁ ih₂ => rw [ih₁ h,ih₂ h,add_zero]
  | @times p q x y _ _ ih₁ ih₂ =>
    by_cases t : p<0
    · rw [ih₁ t,zero_mul]
    · rw [ih₂ (by omega),mul_zero]

theorem Hom.tag_eq (ha : Hom e a) : tag k n a = monomial e.toNat a := by
  induction ha with
  | zero => rw [map_zero,map_zero]
  | scalar c => exact (tag k n).commutes c
  | time i => exact descend_x (label k) (label_ok k n) i false
  | form i => exact descend_x (label k) (label_ok k n) i true
  | plus _ _ ih₁ ih₂ => rw [map_add,ih₁,ih₂,map_add]
  | @times p q x y hx hy ih₁ ih₂ =>
    by_cases u : p<0
    · rw [hx.negative u,zero_mul,map_zero,map_zero]
    by_cases v : q<0
    · rw [hy.negative v,mul_zero,map_zero,map_zero]
    rw [map_mul,ih₁,ih₂,monomial_mul_monomial,show (p+q).toNat=p.toNat+q.toNat by omega]

def projGrade (k : Type) [Field k] (n : ℕ) (e : ℤ) : Module.End k (Forms k n) where
  toFun z := if e<0 then 0 else (tag k n z).coeff e.toNat
  map_add' x y := by split <;> simp_all
  map_smul' c x := by split <;> simp_all

theorem Hom.proj (ha : Hom e a) (f : ℤ) :
    projGrade k n f a = if e=f then a else 0 := by
  change (if f<0 then 0 else (tag k n a).coeff f.toNat) = _
  by_cases h : e<0
  · simp [ha.negative h]
  rw [ha.tag_eq,coeff_monomial]
  split_ifs <;> first | rfl | omega

theorem pieces_independent (k : Type) [Field k] (n : ℕ) : iSupIndep (piece k n) := by
  intro e
  have h : (⨆ (f : ℤ) (_ : f ≠ e), piece k n f) ≤ LinearMap.ker (projGrade k n e) := by
    refine iSup_le fun f => iSup_le fun hf => ?_
    intro z hz
    rw [LinearMap.mem_ker,Hom.proj hz,if_neg hf]
  apply Disjoint.mono_right h
  rw [Submodule.disjoint_def]
  intro z hz he
  rwa [LinearMap.mem_ker,Hom.proj hz,if_pos rfl] at he

theorem pieces_span (k : Type) [Field k] (n : ℕ) : (⨆ e, piece k n e) = ⊤ := by
  let B := ⨆ e, piece k n e
  have inc : ∀ (e : ℤ) (z : Forms k n), Hom e z → z ∈ B :=
    fun e _ hz => le_iSup (piece k n) e hz
  have left : ∀ (e : ℤ) (z : Forms k n), Hom e z → B ≤ B.comap (LinearMap.mul k _ z) := by
    intro e z hz
    refine iSup_le fun f => ?_
    intro w hw
    exact inc (e+f) _ (Hom.times hz hw)
  have right : ∀ w ∈ B, B ≤ B.comap ((LinearMap.mul k _).flip w) := by
    intro w hw
    refine iSup_le fun e => ?_
    intro z hz
    exact left e z hz hw
  apply top_unique
  intro z _
  refine generate (P:=fun u => u ∈ B) (fun c => inc 0 _ (Hom.scalar c)) ?_
    (fun _ w hx hw => right w hw hx) (fun _ _ hx hy => B.add_mem hx hy) z
  intro i b
  cases b
  · exact inc 0 _ (Hom.time i)
  · exact inc 1 _ (Hom.form i)

theorem grading (k : Type) [Field k] (n : ℕ) : DirectSum.IsInternal (piece k n) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (pieces_independent k n) (pieces_span k n)

#print axioms Hom.negative
#print axioms Hom.tag_eq
#print axioms Hom.proj
#print axioms pieces_independent
#print axioms pieces_span
#print axioms grading
end HigherReconstruction.HRForms
end
