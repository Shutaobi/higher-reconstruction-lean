import HigherReconstruction.DiagonalSection31CFOriginalForgetReadsHarmonicPhase31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The affine substitutions in Kontsevich §5.2, once the actual
two ordered leaf paths have been read in an existing chart. The
common prefix is precisely through the first separating ancestor.
This file neither selects paths nor constructs a corner chart. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

abbrev CF31MagnifyingStep := (ℝ × ℝ) × ℝ

def cf31GraftPath : List CF31MagnifyingStep → (ℝ × ℝ) → ℝ × ℝ
  | [], u => u
  | a :: t, u => a.1 + a.2 • cf31GraftPath t u

def cf31GraftScale : List CF31MagnifyingStep → ℝ
  | [] => 1
  | a :: t => a.2 * cf31GraftScale t

theorem cf31GraftPath_sub31 (common : List CF31MagnifyingStep) (u v : ℝ × ℝ) :
    cf31GraftPath common u - cf31GraftPath common v = cf31GraftScale common • (u-v) := by
  induction common with
  | nil => simp only [cf31GraftPath, cf31GraftScale, one_smul]
  | cons a common ih =>
    change (a.1 + a.2 • cf31GraftPath common u) - (a.1 + a.2 • cf31GraftPath common v) =
      (a.2 * cf31GraftScale common) • (u-v)
    calc
      _ = a.2 • cf31GraftPath common u - a.2 • cf31GraftPath common v := by
        abel
      _ = (a.2 * cf31GraftScale common) • (u-v) := by rw [← smul_sub, ih, smul_smul]

theorem cf31GraftScale_pos31 (common : List CF31MagnifyingStep)
    (h : ∀ a ∈ common, 0 < a.2) : 0 < cf31GraftScale common := by
  revert h
  induction common with
  | nil =>
    intro _
    exact zero_lt_one
  | cons a common ih =>
    intro h
    exact mul_pos (h a List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem cf31GraftPath_append31 (common branch : List CF31MagnifyingStep) (u : ℝ × ℝ) :
    cf31GraftPath (common ++ branch) u = cf31GraftPath common (cf31GraftPath branch u) := by
  induction common with
  | nil => rfl
  | cons a common ih =>
    change a.1 + a.2 • cf31GraftPath (common ++ branch) u =
      a.1 + a.2 • cf31GraftPath common (cf31GraftPath branch u)
    rw [ih]

/-- The two residual branches are the tails after the shared ancestor.
If they leave through different children and the subsequent active
scales are zero at this chart center, their difference is nonzero
and has strictly positive Euclidean squared radius. -/
theorem cf31GraftBranch_centerRadius31 (p q : ℝ × ℝ) (hpq : p ≠ q)
    (l r : List CF31MagnifyingStep) :
    0 < radius (cf31GraftPath ((p,0)::l) 0 - cf31GraftPath ((q,0)::r) 0) := by
  simp only [cf31GraftPath, zero_smul, add_zero]
  have hn : p-q ≠ 0 := sub_ne_zero.2 hpq
  let z := p-q
  change 0 < radius z
  by_cases hx : z.1 = 0
  · have hy : z.2 ≠ 0 := by
      intro hy
      exact hn (show z = 0 from Prod.ext hx hy)
    change 0 < z.1*z.1 + z.2*z.2
    rw [hx, zero_mul, zero_add]
    simpa only [pow_two] using (sq_pos_of_ne_zero (a := z.2) hy)
  · change 0 < z.1*z.1 + z.2*z.2
    exact add_pos_of_pos_of_nonneg
      (by simpa only [pow_two] using (sq_pos_of_ne_zero (a := z.1) hx)) (mul_self_nonneg z.2)

/-- Smoothness of each affine substitution in the original real
chart, recursively through an arbitrary finite branch. The chart
input contains its existing smooth positions and scale functions;
there is no phase smoothness input. -/
theorem cf31GraftPath_contDiffOn31 {b n : ℕ} {N : Set (Chart ℝ b n)}
    (L : List ((Chart ℝ b n → ℝ × ℝ) × (Chart ℝ b n → ℝ)))
    (h : ∀ a ∈ L, ContDiffOn ℝ 1 a.1 N ∧ ContDiffOn ℝ 1 a.2 N) :
    ContDiffOn ℝ 1 (fun y => cf31GraftPath (L.map (fun a => (a.1 y, a.2 y))) 0) N := by
  revert h
  induction L with
  | nil =>
    intro _
    exact contDiffOn_const
  | cons a L ih =>
    intro h
    have ha := h a List.mem_cons_self
    have ht : ContDiffOn ℝ 1 (fun y => cf31GraftPath (L.map (fun q => (q.1 y,q.2 y))) 0) N :=
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    exact ha.1.add (ha.2.smul ht)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31GraftPath_sub31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31GraftScale_pos31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31GraftPath_append31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31GraftBranch_centerRadius31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31GraftPath_contDiffOn31
