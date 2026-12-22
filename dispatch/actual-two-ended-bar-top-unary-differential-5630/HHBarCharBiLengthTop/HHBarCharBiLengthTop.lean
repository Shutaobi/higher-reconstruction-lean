import HigherReconstruction.HHBarCharBiLengthFiltration

/-! The top quotient of the original two-sided length filtration sees
only unary letters. Binary multiplication and the length-one removal
term genuinely lower the length, even in the unbounded grading. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ}

def unaryTaylor (D : RawDG k g) (w : List A) : L k A :=
  if w.length=1 then D.m w else 0

def binaryTaylor (D : RawDG k g) (w : List A) : L k A :=
  if w.length=2 then D.m w else 0

theorem actualTaylor_split (D : RawDG k g) (w : List A) :
    D.m w = unaryTaylor D w + binaryTaylor D w := by
  cases w with
  | nil => simp [unaryTaylor,binaryTaylor,RawDG.m]
  | cons a w =>
    cases w with
    | nil => simp [unaryTaylor,binaryTaylor]
    | cons b w =>
      cases w with
      | nil => simp [unaryTaylor,binaryTaylor]
      | cons c w => simp [unaryTaylor,binaryTaylor,RawDG.m]

def unaryBar (D : RawDG k g) : Op k A := insertionBar g (unaryTaylor D)

def binaryBar (D : RawDG k g) : Op k A := insertionBar g (binaryTaylor D)

theorem actualBar_split (D : RawDG k g) : D.b = unaryBar D + binaryBar D := by
  apply ext_word
  intro w
  rw [RawDG.b,unaryBar,binaryBar,LinearMap.add_apply]
  simp only [insertionBar_word]
  have h : ∀ l : List (ThreePieces A),
      (l.map (insertAt g D.m)).sum =
        (l.map (insertAt g (unaryTaylor D))).sum +(l.map (insertAt g (binaryTaylor D))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold insertAt
      rw [actualTaylor_split D x.2.1,map_add,mul_add,add_mul,smul_add]
      abel
  exact h _

theorem upperWords_binary_word (D : RawDG k g) (w : List A) :
    binaryBar D (word w) ∈ upperWords k A (w.length-1) := by
  rw [binaryBar,insertionBar_word]
  have h : ∀ x ∈ insertionSites w, insertAt g (binaryTaylor D) x ∈ upperWords k A (w.length-1) := by
    rintro ⟨l,m,r⟩ hx
    have e := (mem_insertionSites.mp hx)
    by_cases hm : m.length=2
    · simp only [insertAt,binaryTaylor,if_pos hm]
      apply (upperWords k A (w.length-1)).smul_mem
      have hu := upperWords_mul (upperWords_mul (upperWords_word (k:=k) l)
        (upperWords_letter (D.m m))) (upperWords_word (k:=k) r)
      refine supported_imp hu (fun a ha => ?_)
      have hl := congrArg List.length e.1
      simp only [List.length_append,hm] at hl
      change a.length ≤ l.length+1+r.length at ha
      omega
    · simp [insertAt,binaryTaylor,hm]
  generalize insertionSites w = l at h ⊢
  induction l with
  | nil => exact (upperWords k A (w.length-1)).zero_mem
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    exact (upperWords k A (w.length-1)).add_mem (h x (by simp))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem upperWords_binary (D : RawDG k g) {n : ℕ} {x : V k A}
    (hx : x ∈ upperWords k A (n+2)) : binaryBar D x ∈ upperWords k A (n+1) := by
  apply map_mem_of_single (V:=upperWords k A (n+1)) (binaryBar D) x
  intro i hi
  have hn : (FreeMonoid.toList i).length ≤ n+2 := (Finsupp.mem_supported k _).mp hx hi
  change binaryBar D (word (FreeMonoid.toList i)) ∈ upperWords k A (n+1)
  refine supported_imp (upperWords_binary_word D (FreeMonoid.toList i)) (fun w hw => ?_)
  change w.length ≤ (FreeMonoid.toList i).length-1 at hw
  omega

theorem algebraicBarTop_unary (D : RawDG k g) {n : ℕ} {x : V k A}
    (hx : x ∈ upperWords k A (n+2)) : bd D x + unaryBar D x ∈ upperWords k A (n+1) := by
  rw [bd_apply,actualBar_split,LinearMap.add_apply]
  have e : letter (D.project x) - (unaryBar D x + binaryBar D x) + unaryBar D x =
      letter (D.project x) - binaryBar D x := by abel
  rw [e]
  exact (upperWords k A (n+1)).sub_mem
    (supported_imp (upperWords_letter (D.project x)) (fun w hw => hw.trans (by omega)))
    (upperWords_binary D hx)

#print axioms actualBar_split
#print axioms upperWords_binary_word
#print axioms upperWords_binary
#print axioms algebraicBarTop_unary
end HigherReconstruction.Characteristic.DiagonalBar
