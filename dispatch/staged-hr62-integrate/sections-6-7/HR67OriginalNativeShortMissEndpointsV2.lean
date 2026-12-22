import HigherReconstruction.GZJetHZero
import HigherReconstruction.CompletedPaths

/-! For genuinely short native paths, excluding the marked
vertex is exactly an endpoint test. This does not assert the
endpoint test for longer paths through an interior vertex. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg
universe u
variable {I J : Type u}

theorem originalNativeShort_miss_iff_endpoints
    (q : GradedQuiver I J) (e : I) (p : q.Path) (hlen : p.arrows.length ≤ 1) :
    (¬ q.Visits e p) ↔ p.start ≠ e ∧ finish q p.start p.arrows ≠ e := by
  rcases p with ⟨v, s, valid⟩
  cases s with
  | nil => simp [GradedQuiver.Visits, finish]
  | cons j t =>
    cases t with
    | nil => simp [GradedQuiver.Visits, finish, not_or]
    | cons j' t =>
      change (j :: j' :: t).length ≤ 1 at hlen
      simp only [List.length_cons] at hlen
      omega

theorem originalNativeFirstShort_missNone_iff {J₀ : Type}
    (q : GradedQuiver (Option Unit) J₀) (p : JetQuotient.Short (pathLength (q:=q)) 1) :
    (¬ q.Visits none p.val.val) ↔
      p.val.val.start = some () ∧ finish q p.val.val.start p.val.val.arrows = some () := by
  have hs (i : Option Unit) : i ≠ none ↔ i = some () := by
    cases i with
    | none => simp
    | some a => cases a; simp
  exact (originalNativeShort_miss_iff_endpoints q none p.val.val p.property).trans
    (and_congr (hs _) (hs _))

#print axioms originalNativeShort_miss_iff_endpoints
#print axioms originalNativeFirstShort_missNone_iff
end HigherReconstruction.PCDual.GZ.Literal
