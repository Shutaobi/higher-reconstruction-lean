import HigherReconstruction.HHSharpPoly

/-! # Graded pieces: each positive length component really is K as O-module. -/
noncomputable section
namespace HigherReconstruction.HHSharp.Laurent
open scoped nonZeroDivisors
universe u
variable (k : Type u) [Field k]

open scoped Classical
open HigherReconstruction.HHBarMap

abbrev Power (n : ℕ) : Submodule (O k) (T k) := LinearMap.range (mono k n)

def powerEquiv (n : ℕ) : K k ≃ₗ[O k] Power k n :=
  LinearEquiv.ofInjective _ (mono_injective k n)

theorem power_not_finite (n : ℕ) : ¬ Module.Finite (O k) (Power k n) :=
  fun _ => not_finite k (Module.Finite.equiv (powerEquiv k n).symm)

theorem power_bijective (n : ℕ) :
    Function.Bijective (fun x : Power k n => t k • x) := by
  let e := powerEquiv k n
  constructor
  · intro x y h
    apply e.symm.injective
    apply (t_bijective k).1
    exact ((map_smul e.symm (t k) x).symm.trans
      (congrArg e.symm h)).trans (map_smul e.symm (t k) y)
  · intro y
    obtain ⟨x,h⟩ := (t_bijective k).2 (e.symm y)
    exact ⟨e x,(map_smul e _ _).symm.trans ((congrArg e h).trans (e.apply_symm_apply y))⟩

def wt (d : ℤ) (n : ℕ) : ℤ := (↑n + 1) * (1-d)
theorem wt_zero (d : ℤ) : wt d 0 = 1-d := by simp [wt]
theorem wt_add (d : ℤ) (n m : ℕ) : wt d n + wt d m = wt d (n+m+1) := by
  unfold wt
  rw [← add_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  congr 1
  omega

variable (d : ℤ) (hd : 2 ≤ d)

include hd in
theorem wt_le (n : ℕ) : wt d n ≤ 1-d := by
  have e : (n : ℤ) * (1-d) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  rw [wt,add_mul,one_mul];omega

include hd in
theorem wt_ne (n : ℕ) : wt d n ≠ 0 := by have := wt_le d hd n;omega

include hd in
theorem wt_inj : Function.Injective (wt d) := by
  intro n m e
  unfold wt at e
  have f := mul_right_cancel₀ (show 1-d ≠ 0 by omega) e
  omega

def W (i : ℤ) : Submodule k (T k) :=
  if i = 0 then LinearMap.range (base k).toLinearMap
  else if h : ∃ n, wt d n = i then (Power k h.choose).restrictScalars k else ⊥

theorem W_zero : W k d 0 = LinearMap.range (base k).toLinearMap := by rw [W,if_pos rfl]

include hd in
theorem W_wt (n : ℕ) : W k d (wt d n) = (Power k n).restrictScalars k := by
  have h : ∃ m, wt d m = wt d n := ⟨n,rfl⟩
  rw [W,if_neg (wt_ne d hd n),dif_pos h,wt_inj d hd h.choose_spec]

theorem base_mem (b : O k) : base k b ∈ W k d 0 := by rw [W_zero];exact ⟨b,rfl⟩

include hd in
theorem mono_mem (n : ℕ) (x : K k) : mono k n x ∈ W k d (wt d n) := by
  rw [W_wt k d hd]
  exact ⟨x,rfl⟩

theorem classify (i : ℤ) (x : T k) (hx : x ∈ W k d i) :
    x = 0 ∨ (i = 0 ∧ ∃ b, x = base k b) ∨ ∃ n a, i = wt d n ∧ x = mono k n a := by
  rw [W] at hx
  split_ifs at hx with z h
  · obtain ⟨b,rfl⟩ := hx
    exact .inr (.inl ⟨z,b,rfl⟩)
  · obtain ⟨a,rfl⟩ := hx
    exact .inr (.inr ⟨_,a,h.choose_spec.symm,rfl⟩)
  · rw [Submodule.mem_bot] at hx;exact .inl hx

include hd in
theorem product {i j : ℤ} {x y : T k} (hx : x ∈ W k d i) (hy : y ∈ W k d j) :
    x*y ∈ W k d (i+j) := by
  rcases classify k d _ _ hx with rfl | ⟨rfl,b,rfl⟩ | ⟨n,a,rfl,rfl⟩
  · rw [zero_mul];exact Submodule.zero_mem _
  · rcases classify k d _ _ hy with rfl | ⟨rfl,c,rfl⟩ | ⟨m,u,rfl,rfl⟩
    · rw [mul_zero];exact Submodule.zero_mem _
    · rw [zero_add,← map_mul];exact base_mem k d _
    · rw [zero_add,base_mono];exact mono_mem k d hd _ _
  · rcases classify k d _ _ hy with rfl | ⟨rfl,c,rfl⟩ | ⟨m,u,rfl,rfl⟩
    · rw [mul_zero];exact Submodule.zero_mem _
    · rw [add_zero,mono_base];exact mono_mem k d hd _ _
    · rw [wt_add,mono_mul];exact mono_mem k d hd _ _

include hd in
theorem outside (i : ℤ) (ne : i ≠ 0) (bound : 1-d < i) : W k d i = ⊥ := by
  have h : ¬ ∃ n, wt d n = i := by
    rintro ⟨n,rfl⟩
    have := wt_le d hd n
    omega
  rw [W,if_neg ne,dif_neg h]

end HigherReconstruction.HHSharp.Laurent
