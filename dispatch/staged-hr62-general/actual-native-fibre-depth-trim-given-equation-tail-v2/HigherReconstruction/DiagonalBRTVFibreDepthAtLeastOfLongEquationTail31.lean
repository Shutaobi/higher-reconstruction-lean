import HigherReconstruction.DiagonalBRTVFibreDepthAtLeastOfEquationTail31
import HigherReconstruction.FCDrop

/-! Trim a given reversed regular equation list without replacing the
equation or reordering the retained suffix. This does not extend [F]. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth
universe u
variable {S : Type u} [CommRing S] [IsLocalRing S]

theorem regularEquationTailSuffix31 (F : S) (l : List S) {d : ℕ}
    (hd : d ≤ l.length) (hm : ∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal S)
    (h : Regular S (l ++ [F])) :
    ∃ p t : List S, l = p ++ t ∧ t.length = d ∧
      (∀ x ∈ t, x ∈ IsLocalRing.maximalIdeal S) ∧ Regular S (t ++ [F]) := by
  induction l with
  | nil =>
    have he : ([] : List S).length = d := le_antisymm (Nat.zero_le d) hd
    exact ⟨[], [], rfl, he, hm, h⟩
  | cons a l ih =>
    by_cases he : (a :: l).length = d
    · exact ⟨[], a :: l, rfl, he, hm, h⟩
    · have hlt : d < (a :: l).length := lt_of_le_of_ne hd (fun e => he (Eq.symm e))
      have hle : d ≤ l.length := Nat.le_of_lt_succ hlt
      have hr : Regular S (l ++ [F]) :=
        tail (show Regular S (a :: (l ++ [F])) from h)
      obtain ⟨p, t, heq, ht, hmt, hrt⟩ :=
        ih hle (fun x hx => hm x (List.mem_cons_of_mem _ hx)) hr
      exact ⟨a :: p, t, congrArg (List.cons a) heq, ht, hmt, hrt⟩

#print axioms regularEquationTailSuffix31
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u v w

theorem depthAtLeast_of_equation_tail_ge31 {k : Type u} {I : Type v} {R : Type w}
    [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] {F : P k I}
    (s : Fibre k R F) (l : List (P k I)) {d : ℕ} (hl : d ≤ l.length)
    (hm : ∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal (P k I))
    (h : Depth.Regular (P k I) (l ++ [F])) : Depth.AtLeast R R d := by
  obtain ⟨_, t, _, ht, hmt, hrt⟩ := Depth.regularEquationTailSuffix31 F l hl hm h
  exact s.depthAtLeast_of_equation_tail31 t ht hmt hrt

#print axioms depthAtLeast_of_equation_tail_ge31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
