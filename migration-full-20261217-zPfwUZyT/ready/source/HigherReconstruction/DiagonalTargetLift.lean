import HigherReconstruction.DiagonalTargetStep

/-!
# Descent from the closed point to the original Hom complexes
The calculation retains the null-homotopy at every step; it does not assume
that reduction mod the maximal ideal reflects homotopies or split maps.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery
open MvPowerSeries DiagonalPowerBoxes DiagonalTower
universe u v w
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {D E : Cochain.{max u v,w} (R k I)}
    {s : Finset I} {a : I} {n : ℤ}
set_option maxHeartbeats 800000
namespace Collection
variable (T : Collection D E B n)
  (b : Based.{max u v,w,0} D) (c : Based.{max u v,w,0} E)
  {z : D.X (n+1)} (hz : D.d (n+1) z = 0)

include b c hz in
theorem descend_one [DecidableEq I] (ha : a ∉ s)
    (h : T.approximate (insert a s) z) : T.approximate s z := by
  obtain ⟨f,hf,y,hy⟩ := h
  choose r hr using fun i => divide (hf i)
  obtain ⟨l,hl⟩ := divide hy
  have e := T.compatible b ha z hz y l f r hr hl
  refine ⟨fun i => f i - T.x.H a _ (r i),fun i => correct c T.x ha (hr i),y + T.y.H a n l,?_⟩
  have g := cut_map (T.y.H a (n+1)) s 0 e
  rw [map_sub,map_sum] at g
  simp only [map_sub,T.natural,Finset.sum_sub_distrib,map_add,
    eq_sub_of_add_eq (T.y.cancel a n l)]
  convert Submodule.sub_mem _ hl g using 1
  abel

include b c hz in
theorem descend (h : T.approximate s z) : T.approximate ∅ z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact h
  | @insert a s ha ih => exact ih (T.descend_one b c hz ha h)

include b c hz in
theorem split (h : T.approximate s z) :
    ∃ f : ∀ i, E.X (T.deg i), (∀ i, E.d _ (f i) = 0) ∧
      ∃ y : D.X n, (∑ i, T.F i (f i)) - z = D.d n y := by
  obtain ⟨f,hf,y,hy⟩ := T.descend b c hz h
  simp only [cut_empty,Submodule.mem_bot,sub_eq_zero] at hf hy
  exact ⟨f,hf,y,hy⟩

#print axioms descend_one
#print axioms descend
#print axioms split
end Collection
end HigherReconstruction.PointRecovery
end
