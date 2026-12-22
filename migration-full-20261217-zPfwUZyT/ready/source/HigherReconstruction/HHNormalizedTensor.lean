import HigherReconstruction.HHTensorHomotopy

/-!
# Restricting the tensor homotopy to strictly normalized homogeneous layers

The unit is not erased on faith: strict unitality gives i(unit)=unit, hence
h(unit)=0 and r(unit)=unit. This forces every surviving term on a word
containing a unit to have a unit, even in arity one. Length zero is retained.
-/

namespace HigherReconstruction.HHArityCone.Word
open BarTriangular BarCoderivation BarVariation BarMarked HHBarMap
noncomputable section
variable {k A B V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {g : A → ℤ} {gB : B → ℤ} {i : Letters k A →ₗ[k] Letters k B}
  {u : A} {v : B} {b : Letters k B →ₗ[k] Letters k B} {p : ℤ} {n : ℕ}

theorem diagonal_degree (gi : Degree g gB 0 i) (w : List A) :
    diagonal i (word w) ∈ Homogeneous k gB (degree g w) := by
  induction w with
  | nil => rw [word_nil, map_one, ← word_nil]; exact word_grade gB []
  | cons a w ih =>
    rw [diag_cons]
    have ha : ∀ y ∈ (i (Finsupp.single a 1)).support, gB y = g a :=
      fun y hy => by simpa only [add_zero] using gi a y hy
    exact grade_mul (letter_grade ha) ih

theorem diagonal_unit (iu : i (Finsupp.single u 1) = Finsupp.single v 1)
    (w : List A) (hw : u ∈ w) :
    diagonal i (word w) ∈ Supported k (fun z => v ∈ z) := by
  rw [diagonal_word]
  exact product_contains_marker (fun a => i (Finsupp.single a 1)) w v ⟨u,hw,iu⟩

theorem prepend_length (x : Letters k B) {y : Words k B} {m : ℕ}
    (hy : y ∈ Supported k (fun z => z.length = m)) :
    letter x * y ∈ Supported k (fun z => z.length = m+1) := by
  have e : letter x ∈ Supported k (fun z => z.length = 1) := by
    apply combination_mem
    intro a _
    exact supported_word rfl
  exact supported_mul e hy (fun a b ha hb => by simp [ha,hb,Nat.add_comm])

theorem tensor_length (f j : Letters k B →ₗ[k] Letters k B) (w : List B) :
    tensor gB f j (word w) ∈ Supported k (fun z => z.length = w.length) := by
  induction w with
  | nil => rw [tensor_nil]; exact Submodule.zero_mem _
  | cons a w ih =>
    rw [tensor_cons, List.length_cons]
    exact Submodule.add_mem _ (prepend_length _ (supported_word rfl))
      (Submodule.smul_mem _ _ (prepend_length _ ih))

theorem tensor_grade {f j : Letters k B →ₗ[k] Letters k B}
    (gf : Degree gB gB (-1) f) (gj : Degree gB gB 0 j) (w : List B) :
    tensor gB f j (word w) ∈ Homogeneous k gB (degree gB w + -1) := by
  induction w with
  | nil => rw [tensor_nil]; exact Submodule.zero_mem _
  | cons a w ih =>
    rw [tensor_cons]
    apply Submodule.add_mem
    · rw [show degree gB (a::w) + -1 = gB a + -1 + degree gB w from
        show gB a + degree gB w + -1 = _ by omega]
      exact grade_mul (letter_grade (gf a)) (word_grade gB w)
    · rw [show degree gB (a::w) + -1 = gB a + 0 + (degree gB w + -1) from
        show gB a + degree gB w + -1 = _ by omega]
      exact Submodule.smul_mem _ _ (grade_mul (letter_grade (gj a)) ih)

theorem tensor_unit {f j : Letters k B →ₗ[k] Letters k B}
    (fu : f (Finsupp.single v 1) = 0)
    (ju : j (Finsupp.single v 1) = Finsupp.single v 1) (w : List B) (hw : v ∈ w) :
    tensor gB f j (word w) ∈ Supported k (fun z => v ∈ z) := by
  induction w with
  | nil => simp at hw
  | cons a w ih =>
    rw [tensor_cons]
    rcases List.mem_cons.mp hw with h|h
    · subst a
      rw [fu, map_zero, zero_mul, zero_add, ju, letter_single, one_smul]
      exact Submodule.smul_mem _ _
        (supported_mul (supported_word (P:=fun z => v ∈ z) (w:=[v]) (by simp))
          (supported_any _) (fun _ _ e _ => List.mem_append_left _ e))
    · exact Submodule.add_mem _
        (supported_mul (supported_any _) (supported_word (P:=fun z => v ∈ z) h)
          (fun _ _ _ e => List.mem_append_right _ e))
        (Submodule.smul_mem _ _
          (supported_mul (supported_any _) (ih h) (fun _ _ _ e => List.mem_append_right _ e)))

/-- Restrict actual precomposition to a layer, via three separate support checks. -/
def preLayer (S : Words k A →ₗ[k] Words k B) {q : ℤ}
    (len : ∀ w : List A, S (word w) ∈ Supported k (fun z => z.length = w.length))
    (unit : ∀ w : List A, u ∈ w → S (word w) ∈ Supported k (fun z => v ∈ z))
    (grad : ∀ w : List A, S (word w) ∈ Homogeneous k gB (degree g w + p - q))
    (φ : layer k V gB v q n) : layer k V g u p n :=
  ⟨⟨φ.val.val.comp S, by
    apply mem_cochains.mpr
    intro w hw
    rw [LinearMap.comp_apply]
    rcases hw with hu|hg
    · exact linear_kill φ.val.val (P:=fun z => v ∈ z)
        (fun z hz => mem_cochains.mp φ.val.property z (.inl hz)) (unit _ hu)
    · exact linear_kill φ.val.val (P:=fun z => degree gB z = degree g w + p - q)
        (fun z hz => mem_cochains.mp φ.val.property z (.inr (by omega))) (grad w)⟩, by
    intro w hw
    exact linear_kill φ.val.val (P:=fun z => z.length = w.length)
      (fun z hz => layer_zero φ z (by omega)) (len _)⟩

namespace GradedRetract
variable (T : GradedRetract g gB i b) (iu : i (Finsupp.single u 1) = Finsupp.single v 1)
include iu in
theorem ru : T.r (Finsupp.single v 1) = Finsupp.single u 1 := by
  rw [← iu, T.ri]

include iu in
theorem hu : T.h (Finsupp.single v 1) = 0 := by
  rw [← iu, T.hi]

include iu in
theorem ju : T.j (Finsupp.single v 1) = Finsupp.single v 1 := by
  rw [j, LinearMap.comp_apply, T.ru iu, iu]

def back (iu : i (Finsupp.single u 1) = Finsupp.single v 1) (φ : layer k V g u p n) :
    layer k V gB v p n :=
  preLayer (diagonal T.r).toLinearMap (diagonal_exact_length T.r)
    (diagonal_unit (T.ru iu)) (fun w => by
      rw [add_sub_cancel_right]
      exact diagonal_degree T.rGrade w) φ

def hom (iu : i (Finsupp.single u 1) = Finsupp.single v 1) (gi : Degree g gB 0 i)
    (φ : layer k V gB v (p+1) n) : layer k V gB v p n :=
  preLayer T.H (tensor_length _ _) (tensor_unit (T.hu iu) (T.ju iu)) (fun w => by
    rw [show degree gB w + p - (p+1) = degree gB w + -1 by omega]
    exact tensor_grade T.hGrade (T.jGrade gi) w) φ

end GradedRetract
end
end HigherReconstruction.HHArityCone.Word
