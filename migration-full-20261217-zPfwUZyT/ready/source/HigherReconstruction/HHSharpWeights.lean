import HigherReconstruction.HHSharpPowers

/-! # Zero differential and canonical k[[t]]-projection on the actual graded algebras. -/
noncomputable section
namespace HigherReconstruction.HHSharp.Laurent
open scoped nonZeroDivisors
universe u
variable (k : Type u) [Field k]

open scoped Classical
open HigherReconstruction.HHBarMap

def read (n : ℕ) : T k →ₗ[k] K k where
  toFun x := (ev k x).coeff (n+1)
  map_add' x y := by rw [map_add,Polynomial.coeff_add]
  map_smul' c x := by
    change (((ev k).restrictScalars k) (c • x)).coeff (n+1) = c • (ev k x).coeff (n+1)
    rw [map_smul,Polynomial.coeff_smul]
    rfl

theorem read_base (n : ℕ) (b : O k) : read k n (base k b) = 0 := by
  change (ev k (base k b)).coeff (n+1) = 0
  rw [ev_base,Polynomial.coeff_C_succ]

theorem read_mono (n m : ℕ) (x : K k) :
    read k n (mono k m x) = if n=m then x else 0 := by
  change (ev k (mono k m x)).coeff (n+1) = _
  simp only [ev_mono,Polynomial.coeff_C_mul_X_pow,Nat.add_right_cancel_iff]

variable (d : ℤ) (hd : 2 ≤ d)

def proj (i : ℤ) : T k →ₗ[k] T k :=
  if i=0 then (base k).toLinearMap.comp ((π k).toLinearMap.restrictScalars k)
  else if h : ∃ n, wt d n = i then
    ((mono k h.choose).restrictScalars k).comp (read k h.choose) else 0

theorem proj_base (i : ℤ) (b : O k) :
    proj k d i (base k b) = if i=0 then base k b else 0 := by
  unfold proj
  split_ifs
  · exact congrArg (base k) (π_base k b)
  · rw [LinearMap.comp_apply,read_base,map_zero]
  · rfl

include hd in
theorem proj_mono (i : ℤ) (m : ℕ) (x : K k) :
    proj k d i (mono k m x) = if i=wt d m then mono k m x else 0 := by
  by_cases z : i=0
  · subst i
    rw [proj,if_pos rfl,if_neg (wt_ne d hd m).symm]
    change base k (π k (mono k m x)) = 0
    rw [π_mono,map_zero]
  rw [proj,if_neg z]
  by_cases u : ∃ n, wt d n = i
  · rw [dif_pos u,LinearMap.comp_apply,read_mono]
    by_cases a : i=wt d m
    · have e := wt_inj d hd (u.choose_spec.trans a)
      rw [if_pos a,if_pos e,e];rfl
    have e : u.choose ≠ m := fun h => a (u.choose_spec.symm.trans (congrArg (wt d) h))
    rw [if_neg a,if_neg e,map_zero]
  rw [dif_neg u,if_neg (fun h => u ⟨m,h.symm⟩),LinearMap.zero_apply]

include hd in
theorem proj_apply (i j : ℤ) (x : T k) (hx : x ∈ W k d j) :
    proj k d i x = if i=j then x else 0 := by
  rcases classify k d _ _ hx with rfl | ⟨rfl,b,rfl⟩ | ⟨n,a,rfl,rfl⟩
  · simp
  · exact proj_base k d i b
  · exact proj_mono k d hd i n a

include hd in
theorem internal : DirectSum.IsInternal (W k d) := by
  apply internal_of_weight_projection _ (proj k d)
  · apply top_unique
    intro x _
    refine induction k (P:=fun t => t ∈ ⨆ i, W k d i) ?_ ?_ ?_ x
    · exact fun b => (le_iSup (W k d) 0) (base_mem k d b)
    · exact fun n a => (le_iSup (W k d) (wt d n)) (mono_mem k d hd n a)
    · exact fun _ _ hx hy => Submodule.add_mem _ hx hy
  · intro i x hx
    rw [proj_apply k d hd i i x hx,if_pos rfl]
  · intro i j ne x hx
    rw [proj_apply k d hd i j x hx,if_neg ne.symm]

def graded : Grading k (T k) (O k) where
  W := W k d
  π := (π k).restrictScalars k
  internal := internal k d hd
  unit := (map_one (base k)) ▸ base_mem k d 1
  product := product k d hd
  nonpos i e := outside k d hd i (by omega) (by omega)
  kill i ne x hx := by
    rcases classify k d _ _ hx with rfl | ⟨e,_⟩ | ⟨n,a,_,rfl⟩
    · exact map_zero _
    · exact (ne e).elim
    · exact π_mono k n a
  good := one_ne_zero

theorem zeroPart : (graded k d hd).ZeroPart := by
  refine ⟨fun b => ⟨base k b,π_base k b⟩,?_⟩
  intro x hx ex
  change x ∈ W k d 0 at hx
  rw [W_zero] at hx
  obtain ⟨b,rfl⟩ := hx
  change π k (base k b) = 0 at ex
  rw [π_base] at ex
  subst b
  exact map_zero _

theorem cut : (graded k d hd).Concentrated (2-d) := by
  apply Grading.concentrated _ (by omega) _ (zeroPart k d hd)
  exact fun i h e => outside k d hd i (by omega) (by omega)

theorem layer_one : (graded k d hd).W (1-d) = (Power k 0).restrictScalars k := by
  rw [← wt_zero d]
  exact W_wt k d hd 0

theorem layer_nonzero : ∃ x ∈ (graded k d hd).W (1-d), x ≠ 0 := by
  rw [layer_one]
  exact ⟨mono k 0 1,⟨1,rfl⟩,(map_ne_zero_iff _ (mono_injective k 0)).mpr one_ne_zero⟩

end HigherReconstruction.HHSharp.Laurent
