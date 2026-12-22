import HigherReconstruction.GZJetHZero
import HigherReconstruction.GZLiteralAtoms

/-! The short native paths of cohomological degree zero are literally
the empty vertex paths and the original forward arrows. Neither the
reverse loops nor the time generators belong to this length-one cut. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical BigOperators
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)
local notation "Γq" => (PCDual.GZ.gamma q)
local notation "len₀" => (pathLength (q:=PCDual.GZ.gamma q))
local notation "S₁" => (JetQuotient.Short len₀ 1)

def originalNativeShortEmpty (i : I) : S₁ :=
  ⟨⟨⟨i,[],trivial⟩,rfl⟩,by decide⟩

def originalNativeShortForward (j : J) : S₁ :=
  ⟨⟨⟨q.src j,[PCDual.GZ.original j],⟨rfl,trivial⟩⟩,rfl⟩,by decide⟩

theorem originalNativeShortForward_injective : Function.Injective (originalNativeShortForward q) := by
  intro a b h
  have he := congrArg (fun p : S₁ => p.val.val.arrows) h
  change ([Sum.inl (Sum.inl a)] : List (Letter I J)) = [Sum.inl (Sum.inl b)] at he
  exact Sum.inl.inj (Sum.inl.inj (List.cons.inj he).1)

theorem originalNativeShortEmpty_ne_forward (i : I) (j : J) :
    originalNativeShortEmpty q i ≠ originalNativeShortForward q j := by
  intro h
  have he := congrArg (fun p : S₁ => p.val.val.arrows) h
  change ([] : List (Letter I J)) = [PCDual.GZ.original j] at he
  cases he

theorem originalNativeShort_cases (p : S₁) :
    (∃ i, p = originalNativeShortEmpty q i) ∨ (∃ j, p = originalNativeShortForward q j) := by
  rcases p with ⟨⟨⟨v,w,hw⟩,hd⟩,hℓ⟩
  cases w with
  | nil => exact Or.inl ⟨v,rfl⟩
  | cons b t =>
    change (b :: t).length ≤ 1 at hℓ
    have hnil : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hℓ; omega)
    subst t
    cases b with
    | inl b =>
      cases b with
      | inl j =>
        have hv : q.src j = v := hw.1
        subst v
        exact Or.inr ⟨j,rfl⟩
      | inr j =>
        change (-1 : ℤ) = 0 at hd
        omega
    | inr i =>
      change (-2 : ℤ) = 0 at hd
      omega

theorem originalNativeShortForward_cut_atom (j : J) :
    JetQuotient.cut len₀ 1 (degreeProjection 0
      (atom (k:=k) (q:=Γq) (q.src j) [PCDual.GZ.original j])) =
      (Pi.single (originalNativeShortForward q j) (1:k) : JetQuotient.Jet len₀ k 1) := by
  let p₀ := (originalNativeShortForward q j).val.val
  have h : atom (k:=k) (q:=Γq) (q.src j) [PCDual.GZ.original j] =
      (Pi.single p₀ (1:k) : (Γq).Path → k) := atom_path p₀
  funext p
  change atom (k:=k) (q:=Γq) (q.src j) [PCDual.GZ.original j] p.val.val = _
  rw [h]
  by_cases hp : p = originalNativeShortForward q j
  · subst p
    simp [p₀,Pi.single_apply]
  · have hp₀ : p.val.val ≠ p₀ := fun h' => hp (Subtype.ext (Subtype.ext h'))
    simp [Pi.single_apply,hp,hp₀]

theorem originalNativeShort_positive_span [Fintype J] (y : JetQuotient.Jet len₀ k 1)
    (hzero : ∀ i, y (originalNativeShortEmpty q i) = 0) :
    y = ∑ j : J, y (originalNativeShortForward q j) •
      (Pi.single (originalNativeShortForward q j) (1:k) : JetQuotient.Jet len₀ k 1) := by
  funext p
  simp only [Finset.sum_apply,Pi.smul_apply]
  rcases originalNativeShort_cases q p with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · rw [hzero i]
    symm
    apply Finset.sum_eq_zero
    intro b _
    simp [Pi.single_apply,originalNativeShortEmpty_ne_forward q i b]
  · rw [Finset.sum_eq_single j]
    · simp [Pi.single_apply,smul_eq_mul]
    · intro b _ hb
      have hne : originalNativeShortForward q j ≠ originalNativeShortForward q b :=
        fun h => hb ((originalNativeShortForward_injective q) h).symm
      simp [Pi.single_apply,hne]
    · intro h
      exact (h (Finset.mem_univ j)).elim

#print axioms originalNativeShort_cases
#print axioms originalNativeShortForward_cut_atom
#print axioms originalNativeShort_positive_span
end HigherReconstruction.PCDual.GZ.Literal
end
