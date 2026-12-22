import HigherReconstruction.DiagonalNormalHom
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Small
variable {I : Type} [Fintype I] [DecidableEq I]

variable (σ : A →ₐ[k] A) (v : Option I → A)

def residual (H : Module.End k (A ⊗[k] A)) (i : I) (n : ℕ) :
    Space k A I (n+1) →ₗ[k] Space k A I (n+1) :=
  LinearMap.id - ((D σ v (n+1)).comp (raise H i (n+1)) + (raise H i n).comp (D σ v n))

theorem on_residual {i : I} {H : Module.End k (A ⊗[k] A)} (anti : Anti σ v i H)
    (m : Cell I (n+1)) (z : A ⊗[k] A) :
    residual σ v H i n (unitAt m z) =
      unitAt m z - (lower σ v (m.add i) (some i) (H z) +
        raise H i n (lower σ v m (some i) z)) := by
  rw [residual,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.add_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,on_raise,on_diff,on_diff,map_sum,
    ← sum_add_distrib]
  rw [sum_eq_single (some i)]
  · intro c _ h
    exact opposite_lower σ v anti m z c h
  · intro h
    exact False.elim (h (mem_univ _))

def clear (n : ℕ) (s : Finset I) : Submodule k (Space k A I n) :=
  Submodule.span k {x | ∃ (m : Cell I n) (z : A ⊗[k] A),
    (∀ i ∈ s, m.count (some i) = 0) ∧ x = unitAt m z}

omit [DecidableEq I] in
theorem clear_single (m : Cell I n) (z : A ⊗[k] A) {s : Finset I}
    (h : ∀ i ∈ s, m.count (some i) = 0) : unitAt m z ∈ clear n s :=
  Submodule.subset_span ⟨m,z,h,rfl⟩

omit [DecidableEq I] in
theorem clear_empty (x : Space k A I n) : x ∈ clear n ∅ := by
  let U : Submodule k (Space k A I n) := clear n ∅
  have e : U.mkQ = 0 := by
    apply space_ext
    intro m a b
    exact (Submodule.Quotient.mk_eq_zero U).mpr (clear_single m (a ⊗ₜ[k] b) (by simp))
  exact (Submodule.Quotient.mk_eq_zero U).mp (LinearMap.congr_fun e x)

theorem clear_step {i : I} {H : Module.End k (A ⊗[k] A)} (anti : Anti σ v i H)
    {s : Finset I} {x : Space k A I (n+1)} (h : x ∈ clear (n+1) s) :
    residual σ v H i n x ∈ clear (n+1) (insert i s) := by
  suffices e : clear (n+1) s ≤ (clear (n+1) (insert i s)).comap (residual σ v H i n) from e h
  apply Submodule.span_le.mpr
  rintro _ ⟨m,z,hz,rfl⟩
  change residual σ v H i n (unitAt m z) ∈ clear (n+1) (insert i s)
  rw [on_residual σ v anti]
  by_cases b : 0 < m.count (some i)
  · rw [same_lower σ v anti m z b,sub_self]
    exact Submodule.zero_mem _
  · have k0 : ∀ j ∈ insert i s, m.count (some j) = 0 := by
      intro j hj
      rcases mem_insert.mp hj with rfl|t
      · omega
      · exact hz j t
    rw [on_none σ v _ _ b,map_zero,add_zero,on_lower σ v _ _ (m.add_pos i),m.prune_add]
    exact Submodule.sub_mem _ (clear_single m z k0) (clear_single m _ k0)

theorem clear_all (H : I → Module.End k (A ⊗[k] A)) (anti : ∀ i, Anti σ v i (H i))
    (sq : ∀ z : Space k A I (n+2), D σ v n (D σ v (n+1) z) = 0)
    (s : Finset I) {x : Space k A I (n+1)} (hx : D σ v n x = 0) :
    ∃ w, x - D σ v (n+1) w ∈ clear (n+1) s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by rw [map_zero,sub_zero];exact clear_empty x⟩
  | @insert i s _ ih =>
    obtain ⟨w,hw⟩ := ih
    let y := x - D σ v (n+1) w
    have hy : D σ v n y = 0 := by unfold y;rw [map_sub,hx,sq,sub_zero]
    have u := clear_step σ v (anti i) hw
    refine ⟨w + raise (H i) i (n+1) y,?_⟩
    rw [map_add,← sub_sub]
    change y - D σ v (n+1) (raise (H i) i (n+1) y) ∈ _
    change residual σ v (H i) i n y ∈ _ at u
    rwa [residual,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.add_apply,
      LinearMap.comp_apply,LinearMap.comp_apply,hy,map_zero,add_zero] at u

#print axioms on_residual
#print axioms clear_step
#print axioms clear_all
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Small
variable {I : Type} [Fintype I] [DecidableEq I]

def periodCell (I : Type) [Fintype I] [DecidableEq I] : Cell I 1 :=
  (Cell.blank I).bump none (by intro; rfl)

omit [DecidableEq I] in
theorem high_clear {x : Space k A I (n+2)} (h : x ∈ clear (n+2) univ) : x=0 := by
  suffices H : (clear (k:=k) (A:=A) (n+2) (univ : Finset I)) ≤ ⊥ from (show x=0 from H h)
  apply Submodule.span_le.mpr
  rintro _ ⟨m,z,hz,rfl⟩
  have e := m.card_none (fun i => hz i (mem_univ _))
  have t := m.once
  omega

theorem low_clear {x : Space k A I 1} (h : x ∈ clear 1 univ) :
    ∃ z : A ⊗[k] A, x = unitAt (periodCell I) z := by
  suffices H : (clear (k:=k) (A:=A) 1 (univ : Finset I)) ≤
      LinearMap.range (unitAt (periodCell I)) by
    obtain ⟨z,hz⟩ := H h
    exact ⟨z,hz.symm⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨m,z,hz,rfl⟩
  rw [m.period_eq (fun i => hz i (mem_univ _))]
  exact ⟨z,rfl⟩

variable (σ : A →ₐ[k] A) (v : Option I → A)

theorem period_diff (z : A ⊗[k] A) :
    D σ v 0 (unitAt (periodCell I) z) =
      unitAt (Cell.blank I) (coeff σ (v none) 1 z) := by
  rw [on_diff,sum_eq_single none]
  · have h : 0 < (periodCell I).count none := by
      rw [periodCell,Cell.bump_count,if_pos rfl];omega
    have g : τ (k:=k) (periodCell I) none = 1 := by
      rw [τ,periodCell,Cell.bump_count,if_pos rfl,if_pos rfl]
      change parity k ((↑(0+1:ℕ):ℤ)-1) = 1
      norm_num [parity]
    rw [on_lower _ _ _ _ h,Cell.blank_eq ((periodCell I).prune none h),g]
  · intro c _ e
    exact on_none σ v _ _ (by
      rw [periodCell,Cell.bump_count,if_neg e,add_zero]
      exact Nat.lt_irrefl 0) z
  · exact fun h => False.elim (h (mem_univ _))

theorem low_inj (inj : Function.Injective (coeff σ (v none) 1))
    {x : Space k A I 1} (hx : x ∈ clear 1 univ) (h : D σ v 0 x = 0) : x=0 := by
  obtain ⟨z,rfl⟩ := low_clear hx
  rw [period_diff] at h
  have a : coeff σ (v none) 1 z = 0 := by
    have e := congrArg (fun u : Space k A I 0 => u (Cell.blank I)) h
    simpa only [unitAt,Finsupp.lsingle_apply,Finsupp.single_eq_same,Finsupp.zero_apply] using e
  rw [show z=0 from inj (a.trans (map_zero _).symm),map_zero]

theorem exact_positive (H : I → Module.End k (A ⊗[k] A)) (anti : ∀ i, Anti σ v i (H i))
    (sq : ∀ z : Space k A I (n+2), D σ v n (D σ v (n+1) z) = 0)
    (inj : Function.Injective (coeff σ (v none) 1))
    (x : Space k A I (n+1)) : D σ v n x = 0 ↔ ∃ w, D σ v (n+1) w = x := by
  constructor
  · intro hx
    obtain ⟨w,hw⟩ := clear_all σ v H anti sq univ hx
    refine ⟨w,Eq.symm (sub_eq_zero.mp ?_)⟩
    cases n with
    | zero =>
      exact low_inj σ v inj hw (by rw [map_sub,hx,sq,sub_zero])
    | succ n => exact high_clear hw
  · rintro ⟨w,rfl⟩
    exact sq w

#print axioms low_inj
#print axioms exact_positive
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
