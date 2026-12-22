import HigherReconstruction.OddRoofBrace

/-! All arities, including 0. A brace of normalized cochains is
normalized. The outer argument need not be normalized if arity is
at most the number of insertions: this handles the binary cup. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
variable {k A B C : Type*} [Field k]
set_option maxHeartbeats 450000

variable {g : A → ℤ} {u : A} {p q : ℤ}
  {f b h : Co k A} {hs : List (Op k A)}

theorem sum_vanish {L : List A} {F : A → Letters k B}
    (h : ∀ x ∈ L, F x = 0) : (L.map F).sum = 0 := by
  rw [List.map_congr_left h]
  simp

theorem linear_vanish {F : A → Letters k B} (h : ∀ x, F x = 0)
    (x : Letters k A) : Finsupp.linearCombination k F x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add,ha,hb,add_zero]
  | single a c => rw [Finsupp.linearCombination_single,h a,smul_zero]

theorem too_many (g : A → ℤ) (hs : List (Op k A)) (d : ℤ) (w : List A)
    (hf : ∀ v : List A, hs.length ≤ v.length → f v = 0) : aux g hs d f w = 0 := by
  induction hs generalizing f w d with
  | nil => exact hf w (Nat.zero_le _)
  | cons x xs ih =>
    obtain ⟨q,h⟩ := x
    simp only [aux]
    apply sum_vanish
    rintro ⟨l,m,r⟩ _
    refine smul_eq_zero_of_right _ (linear_vanish (fun a => ?_) _)
    apply ih
    intro v hv; apply hf
    rw [List.length_cons,List.length_append,List.length_cons]
    omega

def normalList (u : A) (hs : List (Op k A)) := ∀ h ∈ hs, norm u h.2

theorem aux_normal (g : A → ℤ) (hs : List (Op k A)) (d : ℤ) (w : List A)
    (hf : ∀ v : List A, hs.length < v.length → u ∈ v → f v = 0)
    (hh : normalList u hs) (hw : u ∈ w) : aux g hs d f w = 0 := by
  induction hs generalizing f w d with
  | nil => exact hf w (List.length_pos_of_mem hw) hw
  | cons x xs ih =>
    obtain ⟨q,h⟩ := x
    have nh : norm u h := hh _ List.mem_cons_self
    have ns : normalList u xs := fun y hy => hh _ (List.mem_cons_of_mem _ hy)
    simp only [aux]
    apply sum_vanish
    rintro ⟨l,m,r⟩ hc
    rw [← cuts_eq hc,List.mem_append,List.mem_append] at hw
    rcases hw with hl | hm | hr
    · refine smul_eq_zero_of_right _ (linear_vanish (fun a => ?_) _)
      apply too_many
      intro v hv
      apply hf
      · have hpos := List.length_pos_of_mem hl
        simp only [List.length_cons,List.length_append]; omega
      · exact List.mem_append_left _ hl
    · simp only [nh m hm,map_zero,smul_zero]
    · refine smul_eq_zero_of_right _ (linear_vanish (fun a => ?_) _)
      refine ih _ _ ?_ ns hr
      intro v hv hu
      apply hf
      · rw [List.length_cons,List.length_append,List.length_cons]; omega
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hu)

theorem norm.braces (hf : norm u f) (hh : normalList u hs) :
    norm u (brace g f hs) :=
  fun w => aux_normal g hs 0 w (fun v _ => hf v) hh

theorem norm.brackets (hf : norm u f) (hh : norm u h) :
    norm u (bracket g p q f h) := by
  intro w hw
  have n₁ : normalList u [(q,h)] := by
    intro x hx; rw [List.mem_singleton] at hx; subst x; exact hh
  have n₂ : normalList u [(p,f)] := by
    intro x hx; rw [List.mem_singleton] at hx; subst x; exact hf
  rw [bracket,Pi.sub_apply,Pi.smul_apply,hf.braces n₁ w hw,hh.braces n₂ w hw,
    smul_zero,sub_zero]

def binary (b : Co k A) := ∀ w : List A, 2 < w.length → b w = 0

theorem norm.cup (hf : norm u f) (hh : norm u h) (hb : binary b) :
    norm u (cup g b p q f h) := by
  intro w hw
  have n : normalList u [(p,f),(q,h)] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact hf
    · exact hh
  unfold Taylor.cup
  rw [Pi.smul_apply,brace,aux_normal g [(p,f),(q,h)] 0 w (fun v hv _ => hb v hv) n hw,smul_zero]

#print axioms aux_normal
#print axioms norm.braces
#print axioms norm.brackets
#print axioms norm.cup
end HigherReconstruction.OddRoof.Taylor
