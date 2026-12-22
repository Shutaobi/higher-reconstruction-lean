import HigherReconstruction.GZLiteralAtoms

/-! The vertex term of the moment commutator in §6.5, on the same full
path coefficient product that is used before deleting the free vertex. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg Moser
open scoped Classical BigOperators
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

/-- The two based words of the original commutator. Both are included
when the arrow is a loop at the original vertex. -/
def originalTimeTerm (i : I) (a : J) : (gamma q).Path → k :=
  (if q.src a = i then atom (q:=gamma q) i [original a, reverse a] else 0) -
    (if q.dst a = i then atom (q:=gamma q) i [reverse a, original a] else 0)

private theorem doubledWordCoeff (w v : List (J ⊕ J)) :
    word k v w = if w = v then (1 : k) else 0 := by
  by_cases h : w = v
  · subst v
    simp [word]
  · rw [if_neg h]
    exact Finsupp.single_eq_of_ne h

private theorem originalTimeTerm_on_double (i : I) (a : J) (p : (gamma q).Path)
    (hp : p.start = i) (w : List (J ⊕ J)) (hw : w.map double = p.arrows) :
    momentTerm q k i a w = originalTimeTerm (k:=k) q i a p := by
  have hinj : Function.Injective (double (I:=I) (J:=J)) :=
    fun _ _ h => Sum.inl.inj h
  have hm := List.map_injective_iff.mpr hinj
  have hf : p.arrows = [original a, reverse a] ↔ w = [.inl a, .inr a] := by
    rw [← hw]
    change w.map double = ([Sum.inl a, Sum.inr a] : List (J ⊕ J)).map double ↔ _
    exact ⟨fun h => hm h, fun h => congrArg (List.map (double (I:=I))) h⟩
  have hg : p.arrows = [reverse a, original a] ↔ w = [.inr a, .inl a] := by
    rw [← hw]
    change w.map double = ([Sum.inr a, Sum.inl a] : List (J ⊕ J)).map double ↔ _
    exact ⟨fun h => hm h, fun h => congrArg (List.map (double (I:=I))) h⟩
  unfold momentTerm originalTimeTerm
  change ((if q.src a = i then word k [.inl a, .inr a] else 0) : Poly k (J ⊕ J)) w -
      ((if q.dst a = i then word k [.inr a, .inl a] else 0) : Poly k (J ⊕ J)) w =
    ((if q.src a = i then atom (q:=gamma q) i [original a, reverse a] else 0) : (gamma q).Path → k) p -
      ((if q.dst a = i then atom (q:=gamma q) i [reverse a, original a] else 0) : (gamma q).Path → k) p
  refine congrArg₂ (· - ·) ?_ ?_
  · by_cases h : q.src a = i
    · rw [if_pos h, if_pos h, doubledWordCoeff]
      simp [atom, hp, hf]
    · simp [h]
  · by_cases h : q.dst a = i
    · rw [if_pos h, if_pos h, doubledWordCoeff]
      simp [atom, hp, hg]
    · simp [h]

private theorem originalTimeTerm_zero (i : I) (a : J) (p : (gamma q).Path)
    (h₁ : atom (k:=k) (q:=gamma q) i [original a, reverse a] p = 0)
    (h₂ : atom (k:=k) (q:=gamma q) i [reverse a, original a] p = 0) :
    originalTimeTerm (k:=k) q i a p = 0 := by
  have readZero (h : Prop) (f : (gamma q).Path → k) (hf : f p = 0) :
      (if h then f else 0) p = 0 := by
    by_cases H : h
    · rw [if_pos H]
      exact hf
    · simp [H]
  change (if q.src a = i then atom (k:=k) (q:=gamma q) i [original a, reverse a] else 0) p -
    (if q.dst a = i then atom (k:=k) (q:=gamma q) i [reverse a, original a] else 0) p = (0 : k)
  rw [readZero (q.src a = i) _ h₁, readZero (q.dst a = i) _ h₂, sub_zero]

theorem originalTime_bracket_as_words (s : Finset J) (i : I) :
    bracket q k s i = ∑ a ∈ s, originalTimeTerm (k:=k) q i a := by
  funext p
  by_cases hp : p.start = i
  · rw [bracket, if_pos hp, Finset.sum_apply]
    by_cases hw : ∃ w : List (J ⊕ J), w.map double = p.arrows
    · obtain ⟨w, hw⟩ := hw
      have hinj : Function.Injective (double (I:=I) (J:=J)) :=
        fun _ _ h => Sum.inl.inj h
      rw [← hw, read_map hinj]
      calc
        moment q k i s w = ∑ a ∈ s, momentTerm q k i a w := by
          change (Finsupp.lapply w : Poly k (J ⊕ J) →ₗ[k] k) (∑ a ∈ s, momentTerm q k i a) =
            ∑ a ∈ s, (Finsupp.lapply w : Poly k (J ⊕ J) →ₗ[k] k) (momentTerm q k i a)
          rw [map_sum]
        _ = ∑ a ∈ s, originalTimeTerm (k:=k) q i a p :=
          Finset.sum_congr rfl (fun a _ => originalTimeTerm_on_double q i a p hp w hw)
    · rw [read_out _ _ _ hw]
      symm
      apply Finset.sum_eq_zero
      intro a _
      have hf : p.arrows ≠ [original a, reverse a] :=
        fun h => hw ⟨[.inl a, .inr a], h.symm⟩
      have hg : p.arrows ≠ [reverse a, original a] :=
        fun h => hw ⟨[.inr a, .inl a], h.symm⟩
      exact originalTimeTerm_zero q i a p (by simp [atom, hf]) (by simp [atom, hg])
  · rw [bracket, if_neg hp, Finset.sum_apply]
    symm
    apply Finset.sum_eq_zero
    intro a _
    exact originalTimeTerm_zero q i a p (by simp [atom, hp]) (by simp [atom, hp])

#print axioms originalTimeTerm_on_double
#print axioms originalTime_bracket_as_words
end HigherReconstruction.PCDual.GZ.Literal
end
