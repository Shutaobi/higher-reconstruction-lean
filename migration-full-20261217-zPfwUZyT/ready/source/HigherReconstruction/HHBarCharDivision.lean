import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Logic.Function.Iterate

/-!
An algebraic division argument for the polynomial family in §2.4.
To quotient by s + N with N nilpotent, no completed coefficient
extension or infinite series in the family parameter is needed.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Strip
variable {M : Type*} [AddCommGroup M]

structure Division (M : Type*) [AddCommGroup M] where
  x : M →+ M
  N : M →+ M
  σ : M →+ M
  reg : ∀ v, x v = 0 → v = 0
  kill : ∀ v, σ (x v) = 0
  comm : ∀ v, x (N v) = N (x v)
  const : ∀ v, σ v = v → σ (N v) = N v
  nil : ∃ m : ℕ, ∀ v, N^[m] v = 0

namespace Division
variable (B : Division M)

def Y := B.x + B.N

theorem apply_Y (v : M) : B.Y v = B.x v + B.N v := rfl

theorem N_Y (v : M) : B.N (B.Y v) = B.Y (B.N v) := by
  rw [apply_Y,map_add,apply_Y,B.comm]

private theorem sep (n : ℕ) (v : M) (h : B.N^[n] v = 0) (hf : B.σ (B.Y v) = B.Y v) :
    v = 0 := by
  induction n generalizing v with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    have hn := ih (B.N v) h (by rw [← B.N_Y]; exact B.const _ hf)
    rw [apply_Y,hn,add_zero,B.kill] at hf
    exact B.reg _ hf.symm

theorem separate (v : M) (hf : B.σ (B.Y v) = B.Y v) : v = 0 := by
  obtain ⟨m,hm⟩ := B.nil
  exact B.sep m v (hm v) hf

variable (A : AddSubgroup M) (hn : ∀ v ∈ A, B.N v ∈ A)
    (hs : ∀ v ∈ A, B.σ v ∈ A ∧ B.σ (B.σ v) = B.σ v)
    (hd : ∀ v ∈ A, ∃ u ∈ A, B.x u = v - B.σ v)

include hn hs hd in
private theorem divideAt (m : ℕ) (v : M) (hv : v ∈ A) :
    ∃ r ∈ A, B.σ r = r ∧ ∃ w ∈ A, ∃ t, v = r + B.Y w + B.N^[m] t := by
  induction m generalizing v with
  | zero =>
    refine ⟨0,A.zero_mem,map_zero _,0,A.zero_mem,v,?_⟩
    rw [map_zero,zero_add,zero_add,Function.iterate_zero_apply]
  | succ m ih =>
    obtain ⟨u,hu,e⟩ := hd v hv
    obtain ⟨r,hr,f,w,hw,t,g⟩ := ih u hu
    obtain ⟨sv,svv⟩ := hs v hv
    refine ⟨B.σ v - B.N r,A.sub_mem sv (hn r hr),?_,u-B.N w,A.sub_mem hu (hn w hw),-t,?_⟩
    · rw [map_sub,svv,B.const _ f]
    · have aux : B.N^[m] (-t) = -(B.N^[m] t) := by
        clear ih g
        induction m with
        | zero => rfl
        | succ m ih' =>
          rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih',map_neg]
      rw [Function.iterate_succ_apply',aux,map_neg,map_sub,← B.N_Y,apply_Y,e]
      have gn := congrArg B.N g
      rw [map_add,map_add] at gn
      rw [gn]
      abel

include hn hs hd in
theorem divide (v : M) (hv : v ∈ A) :
    ∃ r ∈ A, B.σ r = r ∧ ∃ w ∈ A, v = r + B.Y w := by
  obtain ⟨m,hm⟩ := B.nil
  obtain ⟨r,hr,f,w,hw,t,g⟩ := B.divideAt A hn hs hd m v hv
  rw [hm,add_zero] at g
  exact ⟨r,hr,f,w,hw,g⟩

#print axioms divide
#print axioms separate
end Division
end HigherReconstruction.Characteristic.K.Strip
