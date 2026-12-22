import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Abel

/-!
# The discrete Laurent diagonal for the xz fixture

Fix u = u_R of degree 2 and s = u_L/u_R of degree 0. In a fixed
total degree the Laurent coefficients are the finitely supported
sequences on ℤ recording powers of s. The normalized difference s−1
in u_L−u_R=u(s−1) has degree zero; u changes the total degree.

The outer index is the divided polynomial generator p_j=t^j/j!
in the odd diagonal resolution. It too has *finite* support in the
resolution; its linear dual below has no support bound.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture
open Finsupp
universe u
variable {k : Type u} [Field k]

abbrev Laurent (k : Type u) [Zero k] := ℤ →₀ k
abbrev Jets (V : Type u) [Zero V] := ℕ →₀ V

def sMul : Laurent k →ₗ[k] Laurent k := lmapDomain k k (fun q : ℤ => q + 1)
def sInv : Laurent k →ₗ[k] Laurent k := lmapDomain k k (fun q : ℤ => q - 1)

@[simp] theorem sMul_single (q : ℤ) (x : k) :
    sMul (single q x) = single (q+1) x := Finsupp.mapDomain_single

@[simp] theorem sInv_single (q : ℤ) (x : k) :
    sInv (single q x) = single (q-1) x := Finsupp.mapDomain_single

@[simp] theorem sMul_sInv (v : Laurent k) : sMul (sInv v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | single q x => simp

@[simp] theorem sInv_sMul (v : Laurent k) : sInv (sMul v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | single q x => simp

def diffS : Laurent k →ₗ[k] Laurent k := sMul - LinearMap.id
theorem diffS_apply (v : Laurent k) : diffS v = sMul v - v := rfl

def atOne : Laurent k →ₗ[k] k := Finsupp.lsum k (fun _ => LinearMap.id)

@[simp] theorem atOne_single (q : ℤ) (x : k) : atOne (single q x) = x := by
  simp [atOne]

@[simp] theorem atOne_sMul (v : Laurent k) : atOne (sMul v) = atOne v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | single q x => simp

@[simp] theorem atOne_diffS (v : Laurent k) : atOne (diffS v) = 0 := by
  simp [diffS_apply]

/-- Finitely supported and 1-periodic forces zero. -/
theorem diffS_zero {v : Laurent k} (hv : diffS v = 0) : v = 0 := by
  have h : sMul v = v := sub_eq_zero.mp hv
  have hinj : Function.Injective (fun q : ℤ => q + 1) := fun _ _ => add_right_cancel
  have he (q : ℤ) : v (q+1) = v q := by
    calc
      v (q+1) = sMul v (q+1) := congrArg (fun f : Laurent k => f (q+1)) h.symm
      _ = v q := Finsupp.mapDomain_apply hinj v q
  have hc (q : ℤ) : v q = v 0 := by
    induction q using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (he _).trans ih
    | pred n ih =>
      have ht := he (-(n:ℤ)-1)
      rw [sub_add_cancel] at ht
      exact ht.symm.trans ih
  obtain ⟨i, hi⟩ := v.support.exists_notMem
  ext q
  exact (hc q).trans ((hc i).symm.trans (notMem_support_iff.mp hi))

theorem diffS_injective : Function.Injective (diffS (k := k)) := by
  intro x y h
  exact sub_eq_zero.mp (diffS_zero (by rw [map_sub, h, sub_self]))

/-- Telescoping across positive and negative Laurent powers. -/
theorem mono_difference (q : ℤ) (x : k) :
    ∃ w : Laurent k, diffS w = single q x - single 0 x := by
  induction q using Int.induction_on with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + single (n:ℤ) x, ?_⟩
    rw [map_add, hw, diffS_apply, sMul_single]
    abel
  | pred n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w - single (-(n:ℤ)-1) x, ?_⟩
    rw [map_sub, hw, diffS_apply, sMul_single, sub_add_cancel]
    abel

theorem split_atOne (v : Laurent k) :
    ∃ w : Laurent k, diffS w = v - single 0 (atOne v) := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add _ _ h h' =>
    obtain ⟨w, hw⟩ := h
    obtain ⟨z, hz⟩ := h'
    exact ⟨w + z, by rw [map_add, hw, hz, map_add, single_add]; abel⟩
  | single q x => rw [atOne_single]; exact mono_difference q x

theorem diffS_exact (v : Laurent k) : atOne v = 0 ↔ ∃ w, diffS w = v := by
  constructor
  · intro h; simpa [h] using split_atOne v
  · rintro ⟨w,rfl⟩; exact atOne_diffS w

section PolynomialGenerators
variable {V : Type u} [AddCommGroup V] [Module k V]

def lower (k : Type u) [Field k] [Module k V] : Jets V →ₗ[k] Jets V :=
  Finsupp.lcomapDomain Nat.succ Nat.succ_injective

def raise (k : Type u) [Field k] [Module k V] : Jets V →ₗ[k] Jets V :=
  Finsupp.lmapDomain V k Nat.succ

theorem lower_apply (x : Jets V) (n : ℕ) : lower k x n = x (n+1) := rfl

@[simp] theorem raise_single (n : ℕ) (v : V) :
    raise k (single n v) = single (n+1) v := Finsupp.mapDomain_single

@[simp] theorem lower_single_zero (v : V) : lower k (single 0 v) = 0 := by
  ext i; simp [lower_apply]

@[simp] theorem lower_raise (x : Jets V) : lower k (raise k x) = x :=
  Finsupp.leftInverse_lcomapDomain_mapDomain Nat.succ Nat.succ_injective x

@[simp] theorem lower_single_succ (n : ℕ) (v : V) :
    lower k (single (n+1) v) = single n v := by rw [← raise_single (k := k), lower_raise]

theorem raise_lower (x : Jets V) : raise k (lower k x) + single 0 (x 0) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y z h h' =>
    rw [map_add, map_add, Finsupp.add_apply, single_add, add_add_add_comm, h, h']
  | single n v => cases n <;> simp

end PolynomialGenerators

abbrev W (k : Type u) [Zero k] := Jets (Laurent k)

def S : W k →ₗ[k] W k := Finsupp.mapRange.linearMap sMul
def B : W k →ₗ[k] W k := Finsupp.mapRange.linearMap diffS
def specialize : W k →ₗ[k] Jets k := Finsupp.mapRange.linearMap atOne
def include0 : Jets k →ₗ[k] W k := Finsupp.mapRange.linearMap (lsingle 0)

theorem S_apply (w : W k) (n : ℕ) : S w n = sMul (w n) := rfl
theorem B_apply (w : W k) (n : ℕ) : B w n = diffS (w n) := rfl
theorem specialize_apply (w : W k) (n : ℕ) : specialize w n = atOne (w n) := rfl
theorem include0_apply (w : Jets k) (n : ℕ) : include0 w n = single 0 (w n) := rfl

@[simp] theorem B_single (n : ℕ) (v : Laurent k) :
    B (single n v) = single n (diffS v) := Finsupp.mapRange_single (hf := map_zero diffS)

theorem B_eq (w : W k) : B w = S w - w := Finsupp.ext fun _ => rfl

theorem B_injective : Function.Injective (B (k := k)) := by
  intro x y h
  exact Finsupp.ext fun n => diffS_injective (congrArg (fun p : W k => p n) h)

@[simp] theorem lower_B (w : W k) : lower k (B w) = B (lower k w) :=
  Finsupp.ext fun _ => rfl
@[simp] theorem lower_S (w : W k) : lower k (S w) = S (lower k w) :=
  Finsupp.ext fun _ => rfl
@[simp] theorem lower_specialize (w : W k) : lower k (specialize w) = specialize (lower k w) :=
  Finsupp.ext fun _ => rfl

@[simp] theorem raise_B (w : W k) : raise k (B w) = B (raise k w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp only [map_add, h, h']
  | single n v => simp

@[simp] theorem specialize_S (w : W k) : specialize (S w) = specialize w :=
  Finsupp.ext fun n => atOne_sMul (w n)

@[simp] theorem specialize_B (w : W k) : specialize (B w) = 0 :=
  Finsupp.ext fun n => atOne_diffS (w n)

@[simp] theorem specialize_include0 (w : Jets k) : specialize (include0 w) = w :=
  Finsupp.ext fun n => atOne_single 0 (w n)

theorem B_decomposition (w : W k) : ∃ v, B v = w - include0 (specialize w) := by
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b h h' =>
    obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy⟩ := h'
    exact ⟨x+y, by rw [map_add,hx,hy,map_add,map_add]; abel⟩
  | single n v =>
    obtain ⟨x, hx⟩ := split_atOne v
    refine ⟨single n x, ?_⟩
    have he : specialize (single n v) = single n (atOne v) :=
      Finsupp.mapRange_single (hf := map_zero atOne)
    have hi : include0 (single n (atOne v)) = single n (single 0 (atOne v)) :=
      Finsupp.mapRange_single (hf := map_zero (lsingle (R := k) (0 : ℤ)))
    rw [B_single, hx, he, hi, single_sub]

#print axioms diffS_injective
#print axioms diffS_exact
#print axioms B_decomposition
end HigherReconstruction.AbsoluteFixture
