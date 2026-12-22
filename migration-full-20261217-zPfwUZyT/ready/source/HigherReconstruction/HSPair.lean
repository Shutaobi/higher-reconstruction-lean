import HigherReconstruction.HSAt
import HigherReconstruction.HSFlags

/-!
# Take at most d generators from the regular local chart and lift numerators
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open ResidueDual.Node.Sing
open scoped Classical
universe u
variable {S R : Type u} [CommRing S] [CommRing R] {p I : Ideal S}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800



namespace Chart
variable [IsLocalRing R] (c : Chart p I R) [hp : p.IsPrime]

omit [IsLocalRing R] in
theorem span_list {l : List R} (J : Ideal R) (h : ∀ x ∈ l, x ∈ J) : ideal l ≤ J := by
  induction l with
  | nil => exact bot_le
  | cons x l ih =>
    rw [ideal,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),h x (List.mem_cons_self)⟩

theorem pad {d : ℕ} (l : List R) (hl : l.length ≤ d) (gen : ideal l = maximalIdeal R) :
    ∃ z : Fin d → R, (∀ i, z i ∈ maximalIdeal R) ∧
      ∀ J : Ideal R, (∀ i, z i ∈ J) → maximalIdeal R ≤ J := by
  let z (i : Fin d) := if h : i.val < l.length then l.get ⟨i.val,h⟩ else 0
  refine ⟨z,?_,?_⟩
  · intro i
    dsimp only [z]
    split
    · rw [← gen]
      exact Prime.entry (List.get_mem _ _)
    · exact Ideal.zero_mem _
  · intro J h
    rw [←gen]
    apply span_list
    intro a ha
    obtain ⟨i,rfl⟩ := List.get_of_mem ha
    have e := h ⟨i.val,lt_of_lt_of_le i.isLt hl⟩
    simpa only [z,dif_pos i.isLt] using e

include c hp in
theorem numerator_system {d : ℕ} (l : List R) (hl : l.length ≤ d)
    (gen : ideal l = maximalIdeal R) :
    ∃ x : Fin d → S, (∀ i, x i ∈ p) ∧ ∀ y ∈ p, At p (I ⊔ Ideal.span (Set.range x)) y := by
  obtain ⟨z,hz,all⟩ := pad l hl gen
  choose x s hs he using fun i => c.num (z i)
  refine ⟨x,fun i => (c.fibre _).mp ((he i) ▸ (maximalIdeal R).mul_mem_left _ (hz i)),?_⟩
  intro y hy
  rw [←c.mem_extended le_sup_left]
  refine all _ (fun i => ?_) ((c.fibre y).mpr hy)
  exact ⟨s i,hs i,x i,Ideal.mem_sup_right (Ideal.subset_span ⟨i,rfl⟩),he i⟩

#print axioms pad
#print axioms numerator_system
end Chart

end HigherReconstruction.D5Contact.Formal.Geometry.Height

