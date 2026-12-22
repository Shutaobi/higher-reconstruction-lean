import HigherReconstruction.HHBarCharBiGrade

/-! The actual unnormalized two-sided bar is filtered by the number of
letters, not its cohomological degree. This is the exhaustive upper
length filtration needed for a K-projectivity argument; it is not a
claim of K-projectivity yet. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ}

abbrev upperWords (k : Type*) [Field k] (A : Type*) (n : ℕ) :=
  Supported k (fun w : List A => w.length ≤ n)

theorem upperWords_word (w : List A) : word (k:=k) w ∈ upperWords k A w.length :=
  supported_word (Nat.le_refl _)

theorem upperWords_letter (a : L k A) : letter a ∈ upperWords k A 1 := by
  induction a using letter_ind with
  | zero => rw [map_zero]; exact (upperWords k A 1).zero_mem
  | add u v hu hv => rw [map_add]; exact (upperWords k A 1).add_mem hu hv
  | smul r v hv => rw [map_smul]; exact (upperWords k A 1).smul_mem r hv
  | basis i =>
    rw [letter₀,letter_single,one_smul]
    exact supported_word (by simp)

theorem upperWords_mul {n m : ℕ} {x y : V k A} (hx : x ∈ upperWords k A n)
    (hy : y ∈ upperWords k A m) : x*y ∈ upperWords k A (n+m) :=
  supported_mul hx hy (by
    intro a b ha hb
    simp only [List.length_append]
    exact Nat.add_le_add ha hb)

theorem upperWords_b_word (D : RawDG k g) (w : List A) :
    D.b (word w) ∈ upperWords k A w.length := by
  rw [RawDG.b,insertionBar_word]
  have h : ∀ x ∈ insertionSites w, insertAt g D.m x ∈ upperWords k A w.length := by
    rintro ⟨l,m,r⟩ hx
    have e := (mem_insertionSites.mp hx)
    have hm : 1 ≤ m.length := by
      cases m with
      | nil => exact (e.2 rfl).elim
      | cons i u => simp
    unfold insertAt
    apply (upperWords k A w.length).smul_mem
    have hu := upperWords_mul (upperWords_mul (upperWords_word (k:=k) l)
      (upperWords_letter (D.m m))) (upperWords_word (k:=k) r)
    refine supported_imp hu (fun a ha => ?_)
    have hl := congrArg List.length e.1
    simp only [List.length_append] at hl
    change a.length ≤ l.length+1+r.length at ha
    omega
  generalize insertionSites w = l at h ⊢
  induction l with
  | nil => exact (upperWords k A w.length).zero_mem
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    exact (upperWords k A w.length).add_mem (h x (by simp))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem upperWords_b (D : RawDG k g) {n : ℕ} {x : V k A}
    (hx : x ∈ upperWords k A n) : D.b x ∈ upperWords k A n := by
  apply map_mem_of_single (V:=upperWords k A n) D.b x
  intro i hi
  have hn : (FreeMonoid.toList i).length ≤ n := (Finsupp.mem_supported k _).mp hx hi
  change D.b (word (FreeMonoid.toList i)) ∈ upperWords k A n
  exact supported_imp (upperWords_b_word D (FreeMonoid.toList i)) (fun w hw => hw.trans hn)

theorem upperWords_bd (D : RawDG k g) {n : ℕ} {x : V k A}
    (hx : x ∈ upperWords k A (n+2)) : bd D x ∈ upperWords k A (n+2) := by
  rw [bd_apply]
  exact (upperWords k A (n+2)).sub_mem
    (supported_imp (upperWords_letter (D.project x)) (fun w hw => hw.trans (by omega)))
    (upperWords_b D hx)

def algebraicBarLength (D : RawDG k g) (n : ℕ) (q : ℤ) : Submodule k ((bar D).X q) :=
  (upperWords k A (n+2)).comap (piece k g q).subtype

theorem algebraicBarLength_d (D : RawDG k g) (n : ℕ) {q : ℤ} {x : (bar D).X q}
    (hx : x ∈ algebraicBarLength D n q) :
    (bar D).d q x ∈ algebraicBarLength D n (q+1) :=
  upperWords_bd D hx

#print axioms upperWords_b_word
#print axioms upperWords_b
#print axioms algebraicBarLength_d
end HigherReconstruction.Characteristic.DiagonalBar
