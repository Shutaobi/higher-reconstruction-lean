import HigherReconstruction.DiagonalBRTVBlock
noncomputable section
namespace HigherReconstruction.PointRecovery.Projector
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000


universe w
variable {M : Type w} [AddCommGroup M] [Module (R k I) M]

variable {x : zeroEnd U}
local notation "S" => Periodic (R k I)

def Column.adjoin (c : Column x) (C : Coordinates c.trim) (g : x*x=x) :
    Coordinates x where
  idx := Option C.idx
  w i := i.elim (U.frame.w c.j) C.w
  join := c.cons C
  take := c.scan C
  join_deg n v h := by
    refine Submodule.add_mem _ ?_ (C.join_deg n (fun i => v (some i)) (fun i => h (some i)))
    exact hom_smul c.grade_vector (show Mono (n+U.frame.w c.j) (v none) from h none)
      (by omega)
  take_deg n v h i := by
    cases i with
    | none => exact c.grade n v h
    | some i => exact C.take_deg n v h i
  back := c.back C g
  projector := c.front C

/-- Homogeneous local elimination. Pick a unit entry after reduction,
split off its column, and repeat on a strictly smaller column set.
If all reduced entries vanish then idempotence and adic separation
annihilate the projector, without any freeness assumption on its image. -/
theorem eliminate [Fintype I] (s : Finset U.frame.idx) (g : x*x=x)
    (h : ∀ i, i ∉ s → x.val (U.frame.b i) = 0) : Nonempty (Coordinates x) := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases ne : x = 0
    · subst x;exact ⟨Coordinates.empty U⟩
    obtain ⟨c⟩ := pivot g ne
    have hj : c.j ∈ s := by
      by_contra t
      have a := c.one
      rw [h c.j t,map_zero] at a
      exact zero_ne_one a
    obtain ⟨C⟩ := ih (s.erase c.j) (Finset.erase_ssubset hj) (c.idem g) (by
      intro i hi
      by_cases u : i=c.j
      · subst i; exact c.kills_column
      · exact c.preserves _ (h i (fun a => hi (Finset.mem_erase.mpr ⟨u,a⟩))))
    exact ⟨c.adjoin C g⟩

theorem basis [Fintype I] (g : x*x=x) : Nonempty (Coordinates x) :=
  eliminate Finset.univ g (fun i hi => (hi (Finset.mem_univ i)).elim)

#print axioms Column.adjoin
#print axioms eliminate
#print axioms basis
end HigherReconstruction.PointRecovery.Projector
end
