import HigherReconstruction.GZLiteralAmbient
import HigherReconstruction.GZLiteralFiniteCut

/-! A fixed finite output cut of the literal coefficient differential
depends on a finite input cut. The input cut may be larger: no claim
that the differential preserves an individual length cutoff is used.
For the original tensor model before adjoining h, these are V-length
cuts. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

open CompletedGinzburg CompletedQuotient

universe u
variable {k I J : Type u} [Field k] [Fintype I] [Fintype J]
  (q : GradedQuiver I J)

theorem coefficientDifferential_reduce_finite_lookahead
    (D : CoefficientDifferential (k:=k) q) (N : ℕ) :
    ∃ M : ℕ, N ≤ M ∧
      ∀ x y : q.Path → k, reduce q M x = reduce q M y →
        reduce q N (D.d x) = reduce q N (D.d y) := by
  classical
  letI : Finite (Short q N) := finite_short q N
  letI : Fintype (Short q N) := Fintype.ofFinite _
  have rows (p : Short q N) :
      ∃ s : Finset q.Path, ∀ x y : q.Path → k,
        (∀ a ∈ s, x a = y a) → D.d x p.val = D.d y p.val :=
    coefficient_rows D p.val
  let S (p : Short q N) : Finset q.Path := (rows p).choose
  let len (a : q.Path) : ℕ := a.arrows.length
  let bound (p : Short q N) : ℕ := (S p).sup len
  let M₀ := (Finset.univ : Finset (Short q N)).sup bound
  let M := max N M₀
  refine ⟨M, le_max_left _ _, ?_⟩
  intro x y h
  funext p
  change D.d x p.val = D.d y p.val
  apply (rows p).choose_spec x y
  intro a ha
  have h₁ : len a ≤ bound p := Finset.le_sup (f:=len) ha
  have hp : p ∈ (Finset.univ : Finset (Short q N)) := Finset.mem_univ p
  have h₂ : bound p ≤ M₀ := Finset.le_sup (f:=bound) hp
  have h₃ : a.arrows.length ≤ M := (h₁.trans h₂).trans (le_max_right N M₀)
  exact congrFun h (⟨a, h₃⟩ : Short q M)

#print axioms coefficientDifferential_reduce_finite_lookahead
end HigherReconstruction.PCDual.GZ.Literal
end
