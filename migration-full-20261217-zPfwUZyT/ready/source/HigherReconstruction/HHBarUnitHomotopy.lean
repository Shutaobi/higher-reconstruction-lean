import HigherReconstruction.HHBarUnitOperator

/-!
# §4: a contracting homotopy on the successive unit-position quotients

At the first unrestricted position we insert a unit with the sign of
the preceding word. Its sign flips on b of that word, including its
entire unary contribution when the model is nonminimal.
-/

namespace HigherReconstruction.HHBarMap.Normalization
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] (M : Model k A R) (D : Actions k R V)


variable (φ : C k A V)

noncomputable def unitH (i : ℕ) : C k A V :=
  Finsupp.linearCombination k (fun z : FreeMonoid A =>
    let w := FreeMonoid.toList z
    koszulSign k (degree M.g (w.take i)) • φ (word (w.take i ++ M.u :: w.drop i)))

theorem unitH_word (i : ℕ) (w : List A) :
    unitH M φ i (word w) =
      koszulSign k (degree M.g (w.take i)) • φ (word (w.take i ++ M.u :: w.drop i)) := by
  let f := fun z : FreeMonoid A =>
    let w := FreeMonoid.toList z
    koszulSign k (degree M.g (w.take i)) • φ (word (w.take i ++ M.u :: w.drop i))
  exact (Finsupp.linearCombination_single (v := f) k 1 (FreeMonoid.ofList w)).trans (one_smul k _)

theorem unitH_split (l r : List A) :
    unitH M φ l.length (word (l++r)) =
      koszulSign k (degree M.g l) • φ (word (l++M.u::r)) := by
  rw [unitH_word]
  simp

theorem earlier_H (i : ℕ) (h : Earlier M φ i) : Earlier M (unitH M φ i) i := by
  intro l r hl
  rw [unitH_word]
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show l.length+1 ≤ i from hl)
  rw [show i = l.length + (j+1) by omega,List.take_length_add_append,List.drop_length_add_append,
    List.take_succ_cons,List.drop_succ_cons,List.append_assoc,List.cons_append,
    h l _ hl,smul_zero]

theorem cut_H (l : List A) :
    cut (unitH M φ l.length) (l++[M.u]) =
      koszulSign k (degree M.g l) • cut (cut φ (l++[M.u])) [M.u] := by
  apply ext_word
  intro r
  rw [cut_word,List.append_assoc,List.singleton_append,unitH_split,
    LinearMap.smul_apply,cut_word,cut_word,List.append_assoc,List.singleton_append,List.singleton_append]

theorem support_b (l : List A) :
    M.b (word l) ∈ Supported k (fun w => w.length < l.length+1 ∧
      degree M.g w = degree M.g l + 1) := by
  apply (Finsupp.mem_supported k _).mpr
  intro x hx
  exact ⟨(Finsupp.mem_supported k _).mp (b_short M l) hx,
    (Finsupp.mem_supported k _).mp (b_grade M l) hx⟩

theorem unitH_b (l r : List A) (h : Earlier M φ l.length) :
    unitH M φ l.length (M.b (word l) * word (M.u::r)) =
      -(koszulSign k (degree M.g l) • φ (M.b (word l) * word (M.u::M.u::r))) := by
  let F := (unitH M φ l.length).comp (BarMarked.rightMul (word (M.u::r))) +
    koszulSign k (degree M.g l) • φ.comp (BarMarked.rightMul (word (M.u::M.u::r)))
  have e : F (M.b (word l)) = 0 := by
    apply linear_kill F _ (support_b M l)
    rintro w ⟨hw,hg⟩
    simp only [F,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      rightMul_apply,← word_append]
    by_cases he : w.length = l.length
    · rw [← he,unitH_split,hg,← neg_sign,neg_smul,neg_add_cancel]
    · have hh : w.length < l.length := by omega
      rw [earlier_H M φ _ h w _ hh,h w _ hh,smul_zero,add_zero]
  exact eq_neg_of_add_eq_zero_left e

theorem unitH_identity (l r : List A) (h : Earlier M φ l.length) :
    delta M D (unitH M φ l.length) (word (l++M.u::r)) +
      unitH M (delta M D φ) l.length (word (l++M.u::r)) =
      φ (word (l++M.u::r)) := by
  rw [delta_mark M D _ _ _ (earlier_H M φ _ h),unitH_split,
    delta_mark M D φ _ _ h,cut_H,unitH_b M φ _ _ h,rightOp_smul,rightOp_unit,
    smul_sub,LinearMap.smul_apply,sign_smul_involutive,sign_smul_involutive,
    cut_word,List.append_assoc,List.singleton_append]
  abel

theorem unitH_step (i : ℕ) (h : Earlier M φ i) (dh : Earlier M (delta M D φ) (i+1)) :
    Earlier M (φ - delta M D (unitH M φ i)) (i+1) := by
  intro l r hl
  rw [LinearMap.sub_apply]
  by_cases he : l.length = i
  · subst i
    have e := unitH_identity M D φ l r h
    rw [unitH_split,dh l _ hl,smul_zero,add_zero] at e
    rw [e,sub_self]
  · have hh : l.length < i := by omega
    rw [h l r hh,earlier_delta M D _ i (earlier_H M φ i h) l r hh,sub_self]

#print axioms unitH_identity
#print axioms unitH_step
end HigherReconstruction.HHBarMap.Normalization

