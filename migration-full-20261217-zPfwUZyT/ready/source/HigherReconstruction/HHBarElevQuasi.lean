import HigherReconstruction.HHBarElevDelta
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! A two-periodic quasi-isomorphism out of a minimal complex unfolds
to a quasi-isomorphism on *all* integer fibres. No lifting of entire
cycles, no equivariance of a chosen contracting homotopy is assumed. -/

variable {f : List A → Letters k B} {r : List B → Letters k B}

/-- Quasi-isomorphism from a zero differential source. Parity is imposed
separately; these are plain kernel/image conditions on the total space. -/
structure LeftQuasi (f : List A → Letters k B) (r : List B → Letters k B) : Prop where
  closed : ∀ x, unary r (unary f x) = 0
  reflect : ∀ x y, unary f x = unary r y → x = 0
  onto : ∀ y, unary r y = 0 → ∃ x z, unary f x = y + unary r z

structure LevelQuasi (g : A → ℤ) (h : B → ℤ) (f : List A → Letters k B)
    (r : List B → Letters k B) (n : ℤ) : Prop where
  toCycle : ∀ x ∈ Fiber k g n, unary f x ∈ Fiber k h n ∧ unary r (unary f x) = 0
  reflect : ∀ x ∈ Fiber k g n, ∀ y ∈ Fiber k h (n-1), unary f x = unary r y → x = 0
  onto : ∀ y ∈ Fiber k h n, unary r y = 0 → ∃ x ∈ Fiber k g n, ∃ z ∈ Fiber k h (n-1),
    unary f x = y + unary r z

theorem LeftQuasi.level (e : LeftQuasi f r) (hf : Parity g h 0 f)
    (hr : Parity h h 1 r) (d : Bool) (n : ℤ) :
    LevelQuasi (wt d g) (wt d h) (lift d g h 0 f) (lift d h h 1 r) n := by
  constructor
  · intro x hx
    have hg := hf.unary_fiber hx
    rw [add_zero] at hg
    refine ⟨hg,?_⟩
    apply forget_inj d h (n+1) (fiber_iff.mp (hr.unary_fiber hg))
      (fiber_iff.mp (Submodule.zero_mem _))
    rw [unary_forget, unary_forget, map_zero, e.closed]
  · intro x hx y _ hy
    have eq := congrArg forget hy
    rw [unary_forget, unary_forget] at eq
    have inv := move_forget d g n (fiber_iff.mp hx)
    rw [e.reflect _ _ eq,map_zero] at inv
    exact inv.symm
  · intro y hy dy
    have d₀ := congrArg forget dy
    rw [unary_forget,map_zero] at d₀
    obtain ⟨x,z,c⟩ := e.onto _ d₀
    have norm := congrArg (sieve k d h n) c
    have ef := hf.unary_sieve d n x
    have er := hr.unary_sieve d (n-1) z
    rw [add_zero] at ef
    rw [sub_add_cancel] at er
    rw [map_add, sieve_id (forget_mem hy), ef, er] at norm
    refine ⟨_,move_mem (sieve_mem d g n x),_,move_mem (sieve_mem d h (n-1) z),?_⟩
    rw [hf.unary_fiber_move (sieve_mem d g n x), hr.unary_fiber_move (sieve_mem d h (n-1) z),
      add_zero,sub_add_cancel,norm,map_add,move_forget d h n (fiber_iff.mp hy)]

#print axioms LeftQuasi.level
end HigherReconstruction.Characteristic.Unfold
