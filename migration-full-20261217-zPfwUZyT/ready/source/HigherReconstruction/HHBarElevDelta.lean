import HigherReconstruction.HHBarElevSieve
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! The odd and even branches agree on unary coefficients. The differential
has δ=1; it moves to a different integer slice. -/

variable {δ : ℤ} {f : List A → Letters k B}

theorem Parity.unary_fiber (hf : Parity g h δ f) {x : Letters k (A × ℤ)}
    (hx : x ∈ Fiber k (wt d g) n) :
    unary (lift d g h δ f) x ∈ Fiber k (wt d h) (n+δ) := by
  apply combination_mem
  intro a ha
  apply fiber_iff.mpr
  intro b hb
  have hp := (hf.support d [a] b hb).1
  simpa [degree, fiber_iff.mp hx a ha] using hp

theorem unary_forget (d : Bool) (g : A → ℤ) (h : B → ℤ)
    (δ : ℤ) (f : List A → Letters k B) (x : Letters k (A × ℤ)) :
    forget (unary (lift d g h δ f) x) = unary f (forget x) := by
  have e : forget.comp (unary (lift d g h δ f)) = (unary f).comp forget := by
    apply Finsupp.lhom_ext
    intro a r
    rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by simp,map_smul,map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, forget_single, unary_single, unary_single,
      forget_lift, cross_one, sign_zero, one_smul]
    rfl
  exact LinearMap.congr_fun e x

theorem Parity.unary_fiber_move (hf : Parity g h δ f) {x : Letters k A}
    (hx : x ∈ Bucket k d g n) :
    unary (lift d g h δ f) (move d g n x) = move d h (n+δ) (unary f x) := by
  have e := move_forget d h (n+δ) (fiber_iff.mp (hf.unary_fiber (move_mem hx)))
  rw [unary_forget, forget_move] at e
  exact e.symm

theorem Parity.unary_bucket (hf : Parity g h δ f) {x : Letters k A}
    (hx : x ∈ Bucket k d g n) :
    unary f x ∈ Bucket k d h (n+δ) := by
  have e := forget_mem (hf.unary_fiber (move_mem hx))
  rw [unary_forget,forget_move] at e
  exact e

#print axioms Parity.unary_fiber_move
#print axioms unary_forget
end HigherReconstruction.Characteristic.Unfold
