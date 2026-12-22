import HigherReconstruction.ContactBarLogAssemble
import Mathlib.Algebra.MonoidAlgebra.Support

/-! Normalize the genuine ordered-partition bar map. Positivity of the
unary difference suffices: actual higher Taylor slots shorten words. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog
open Finset Finsupp HigherReconstruction.BarTriangular

variable {k B : Type*} [Field k]
variable (e : B → ℕ)

private theorem supAdd {x y : Words k B} {w : FreeMonoid B}
    (hw : w ∈ (x+y).support) : w ∈ x.support ∨ w ∈ y.support := by
  classical
  by_contra! h
  apply (Finsupp.mem_support_iff.mp hw)
  rw [Finsupp.add_apply,notMem_support_iff.mp h.1,notMem_support_iff.mp h.2,add_zero]

private theorem letter_support (f : Letters k B) {w : FreeMonoid B}
    (hw : w ∈ (letter f).support) :
    ∃ a ∈ f.support, w = FreeMonoid.ofList [a] := by
  classical
  by_contra! h
  apply Finsupp.mem_support_iff.mp hw
  rw [letter,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  simp [word,MonoidAlgebra.single_apply]
  intro z
  exact (h a ha z.symm).elim

private theorem suppMul {x y : Words k B} {w : FreeMonoid B}
    (hw : w ∈ (x*y).support) :
    ∃ a ∈ x.support, ∃ b ∈ y.support, w = a*b := by
  classical
  obtain ⟨a,ha,b,hb,h⟩ := Finset.mem_image₂.mp (MonoidAlgebra.support_mul x y hw)
  exact ⟨a,ha,b,hb,h.symm⟩

private theorem ext_append_word (a b : List B) :
    exteriorTotal e (a++b) = exteriorTotal e a + exteriorTotal e b := by
  simp [exteriorTotal]

def UnaryPositive (u : Letters k B →ₗ[k] Letters k B) : Prop :=
  ∀ a b, (u (Finsupp.single a 1)) b - (Finsupp.single a (1:k)) b ≠ 0 → e a < e b

private theorem unary_ge (u : Letters k B →ₗ[k] Letters k B)
    (h : UnaryPositive e u) (a b : B) (hn : u (Finsupp.single a 1) b ≠ 0) : e a ≤ e b := by
  classical
  by_cases ζ : a=b
  · subst b; exact le_rfl
  · apply (h a b ?_).le
    simpa [Finsupp.single_eq_of_ne (Ne.symm ζ)] using hn

private theorem wordDiag_cons (u : Letters k B →ₗ[k] Letters k B) (a : B) (w : List B) :
    diagonal u (word (a::w)) = letter (u (Finsupp.single a 1)) * diagonal u (word w) := by
  rw [diagonal_word,diagonal_word]
  rfl

theorem unary_word_ge (u : Letters k B →ₗ[k] Letters k B) (h : UnaryPositive e u)
    (v : List B) (w : FreeMonoid B) (hw : w ∈ (diagonal u (word v)).support) :
    (FreeMonoid.toList w).length = v.length ∧
      exteriorTotal e v ≤ exteriorTotal e (FreeMonoid.toList w) := by
  induction v generalizing w with
  | nil =>
    rw [word_nil,map_one] at hw
    have hw' : w=1 := by simpa using Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst w
    exact ⟨rfl,le_rfl⟩
  | cons a v ih =>
    rw [wordDiag_cons] at hw
    obtain ⟨a',ha',b',hb',rfl⟩ := suppMul hw
    obtain ⟨b,hb,rfl⟩ := letter_support (u (Finsupp.single a 1)) ha'
    obtain ⟨hl,hg⟩ := ih b' hb'
    have hle := unary_ge e u h a b (Finsupp.mem_support_iff.mp hb)
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList,
      List.singleton_append, List.length_cons, exteriorTotal,List.map_cons,List.sum_cons] at hl hg ⊢
    exact ⟨by omega, by omega⟩

theorem unary_word_diff (u : Letters k B →ₗ[k] Letters k B) (h : UnaryPositive e u)
    (v : List B) (w : FreeMonoid B) (hw : w ∈ (diagonal u (word v)-word v).support) :
    (FreeMonoid.toList w).length = v.length ∧
      exteriorTotal e v < exteriorTotal e (FreeMonoid.toList w) := by
  induction v generalizing w with
  | nil => simp [word_nil] at hw
  | cons a v ih =>
    have expansion :
        diagonal u (word (a::v)) - word (a::v) =
          word [a] * (diagonal u (word v)-word v) +
            letter (u (Finsupp.single a 1)-Finsupp.single a 1) * diagonal u (word v) := by
      change diagonal u (word (a::v)) - word ([a]++v) = _
      rw [wordDiag_cons,word_append,map_sub,letter_single,one_smul,
        sub_mul,mul_sub]
      abel
    rw [expansion] at hw
    rcases supAdd hw with hh | hh
    · obtain ⟨p,hp,b,hb,rfl⟩ := suppMul hh
      have hp' : p = FreeMonoid.ofList [a] := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
      subst p
      obtain ⟨hb',hb''⟩ := ih b hb
      simp only [FreeMonoid.toList_mul,FreeMonoid.toList_ofList,
        List.singleton_append,List.length_cons,exteriorTotal,List.map_cons,List.sum_cons] at hb' hb'' ⊢
      exact ⟨by omega,by omega⟩
    · obtain ⟨p,hp,b,hb,rfl⟩ := suppMul hh
      obtain ⟨a',ha',rfl⟩ := letter_support _ hp
      obtain ⟨hb',hb''⟩ := unary_word_ge e u h v b hb
      have hra := h a a' (by simpa only [Finsupp.sub_apply] using Finsupp.mem_support_iff.mp ha')
      simp only [FreeMonoid.toList_mul,FreeMonoid.toList_ofList,
        List.singleton_append,List.length_cons,exteriorTotal,List.map_cons,List.sum_cons] at hb' hb'' ⊢
      exact ⟨by omega,by omega⟩

theorem taylor_triangular (f : List B → Letters k B) (u : Letters k B →ₗ[k] Letters k B)
    (hu : ∀ a, f [a] = u (Finsupp.single a 1)) (hp : UnaryPositive e u) :
    Triangular (expand f - 1) e := by
  intro x y h
  let x' := FreeMonoid.ofList x
  have hx : x' ∈ (expand f (word y) - word y).support := Finsupp.mem_support_iff.mpr h
  have eq : expand f (word y) - word y =
      (expand f (word y) - diagonal u (word y)) + (diagonal u (word y) - word y) := by abel
  rw [eq] at hx
  rcases supAdd hx with hx | hx
  · exact Or.inl (mem_short.mp (expand_diagonal_error f u hu y) x' hx)
  · exact Or.inr (unary_word_diff e u hp y x' hx)

variable [CharZero k]

theorem normalized_taylor_log (f : List B → Letters k B) (u : Letters k B →ₗ[k] Letters k B)
    (hu : ∀ a, f [a] = u (Finsupp.single a 1)) (hp : UnaryPositive e u)
    (l : ℕ) (he : ∀ i, e i ≤ l) :
    let N := expand f - 1
    let nil : LocallyNilpotent N := triangular_locally_nilpotent N e l he (taylor_triangular e f u hu hp)
    let L := logarithm N nil
    ∀ x, deconcat (L x) = TensorProduct.map L 1 (deconcat x) + TensorProduct.map 1 L (deconcat x) := by
  dsimp only
  apply normalized_bar_log (expand f) e l he _ (taylor_triangular e f u hu hp)
  intro x
  exact congrArg (fun p : Words k B →ₗ[k] _ => p x) (expand_is_coalgebra f)

#print axioms taylor_triangular
#print axioms normalized_taylor_log
end HigherReconstruction.ContactFormal.BarLog
