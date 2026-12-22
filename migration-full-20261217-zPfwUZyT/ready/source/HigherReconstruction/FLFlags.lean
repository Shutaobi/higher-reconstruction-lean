import HigherReconstruction.FLRes

/-!
# A low-dimensional regular local ring has a principal maximal ideal
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing FiniteQuotient FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open scoped Classical
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [AddCommGroup M] [Module S M]



namespace Prime

theorem entry {l : List S} {a : S} (h : a ∈ l) : a ∈ ideal l := by
  induction l with
  | nil => exact (List.not_mem_nil h).elim
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl|hm
    · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    · exact Ideal.mem_sup_left (ih hm)

theorem last_nz {a : S} (r : Weak S [a]) : NZ (⊥ : Ideal S) a := by
  intro u hu
  rw [Weak] at r
  have h := r.2 u
  rw [Depth.nil,Depth.nil] at h
  exact h hu

variable [IsLocalRing S]

theorem low_generators (l : List S) (g : ideal l = maximalIdeal S) (r : Weak S l)
    (lo : ¬ Two ⊥ (maximalIdeal S)) :
    (¬One ⊥ (maximalIdeal S) → maximalIdeal S = ⊥) ∧
      ∃ a ∈ maximalIdeal S, maximalIdeal S ≤ Ideal.span {a} := by
  have hm : ∀ a ∈ l, a ∈ maximalIdeal S := by
    intro a ha
    rw [←g]
    exact entry ha
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ => g.symm,0,(maximalIdeal S).zero_mem,g.symm.trans_le bot_le⟩
  | append_singleton l a _ =>
    have ha := hm a (by simp)
    have nz := last_nz (suffix l [a] r)
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨fun h => (h (below (inferInstance : (maximalIdeal S).IsPrime) bot_le ha nz)).elim,a,ha,?_⟩
      rw [←g,List.nil_append,ideal,ideal,bot_sup_eq]
    | append_singleton l b _ =>
      have hb := hm b (by simp)
      rw [List.append_assoc,List.singleton_append] at r
      have h := suffix l [b,a] r
      rw [Weak] at h
      have nz' : NZ (addOne ⊥ a) b := by
        intro u hu
        have he := h.2 u
        rw [Depth.scalar] at he
        exact he hu
      exact (lo (two_of_regular (inferInstance : (maximalIdeal S).IsPrime) bot_le ha hb nz nz')).elim

#print axioms low_generators
end Prime
end HigherReconstruction.D5Contact.Formal.Geometry.Height

