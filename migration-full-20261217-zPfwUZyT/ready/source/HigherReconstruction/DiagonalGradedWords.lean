import HigherReconstruction.DiagonalEndPick
import HigherReconstruction.SemilinearExterior

/-!
# Integer-graded exterior words with a bound on letter count

The bound is used only to justify induction for the Clifford symbol.
Scalar Laurent powers have degree twice their exponent.
-/
namespace HigherReconstruction.DiagonalWord
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators DiagonalWeights
variable {A : Type*} [CommRing A] {V : Type*} [AddCommGroup V] [Module (Periodic A) V]
  {U : ℤ → V → Prop} {n m : ℤ} {x y : Ext (Periodic A) V} {r s : ℕ}

inductive Term (U : ℤ → V → Prop) : ℕ → ℤ → Ext (Periodic A) V → Prop where
  | one {r} : Term U r 0 1
  | zero {r n} : Term U r n 0
  | add {r n x y} : Term U r n x → Term U r n y → Term U r n (x+y)
  | smul {r n m x} {c : Periodic A} : Mono m c → Term U r n x → Term U r (m+n) (c • x)
  | wedge {r n m x v} : U m v → Term U r n x →
      Term U (r+1) (m+n) (ExteriorAlgebra.ι (Periodic A) v * x)
  | more {r n x} : Term U r n x → Term U (r+1) n x

def Form (U : ℤ → V → Prop) (n : ℤ) (x : Ext (Periodic A) V) : Prop := ∃ r, Term U r n x

theorem Term.weaken (h : Term U r n x) (e : r≤s) : Term U s n x := by
  induction e with
  | refl => exact h
  | step _ h => exact h.more

theorem Term.neg (h : Term U r n x) : Term U r n (-x) := by
  have h' := Term.smul (Mono.one (A := A)).neg h
  simpa using h'

theorem Term.sub (h : Term U r n x) (g : Term U r n y) : Term U r n (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Term.contract (h : Term U r n x) (a : Module.Dual (Periodic A) V) (q : ℤ)
    (ha : ∀ {j v}, U j v → Mono (q+j) (a v)) :
    Term U r (q+n) (CompletedDiagonalOperators.contract a x) := by
  induction h with
  | one => rw [CliffordAlgebra.contractLeft_one]; exact zero
  | zero => rw [map_zero]; exact zero
  | add _ _ h k => rw [map_add]; exact h.add k
  | @smul r n m x c hc _ h => rw [map_smul,add_left_comm]; exact smul hc h
  | @wedge r n m x v hv hx h =>
    rw [CliffordAlgebra.contractLeft_ι_mul]
    apply Term.sub
    · rw [← add_assoc]; exact (smul (ha hv) hx).more
    · rw [add_left_comm]; exact wedge hv h
  | more _ h => exact h.more

theorem Form.zero (U : ℤ → V → Prop) (n : ℤ) : Form (A := A) U n 0 := ⟨0,.zero⟩
theorem Form.one (U : ℤ → V → Prop) : Form (A := A) U 0 1 := ⟨0,.one⟩

theorem Form.add (h : Form U n x) (k : Form U n y) : Form U n (x+y) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := k
  exact ⟨max r s,(hr.weaken (le_max_left _ _)).add (hs.weaken (le_max_right _ _))⟩

theorem Form.smul {c : Periodic A} (hc : Mono m c) (h : Form U n x) : Form U (m+n) (c • x) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,.smul hc hr⟩

theorem Form.wedge {v : V} (hv : U m v) (h : Form U n x) :
    Form U (m+n) (ExteriorAlgebra.ι (Periodic A) v * x) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r+1,.wedge hv hr⟩

theorem Form.mul (hx : Form U n x) (hy : Form U m y) : Form U (n+m) (x*y) := by
  obtain ⟨r,h⟩ := hx
  induction h with
  | one => rwa [one_mul,zero_add]
  | zero => rw [zero_mul]; exact zero U _
  | add _ _ h k => rw [add_mul]; exact h.add k
  | smul hc _ h => rw [smul_mul_assoc,add_assoc]; exact smul hc h
  | wedge hv _ h => rw [mul_assoc,add_assoc]; exact wedge hv h
  | more _ h => exact h

#print axioms Term.contract
#print axioms Form.mul
end
end HigherReconstruction.DiagonalWord
