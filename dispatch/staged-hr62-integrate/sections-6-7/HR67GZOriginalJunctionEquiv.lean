import HigherReconstruction.HR67GZOriginalJunctionOuter

/-! A matching junction is the actual length-(n+1) composable basis path.
Both the endpoints and the signed degree are the original ones. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg
open CompletedPathProduct (wordDegree)
open scoped Classical
universe u
variable {I J : Type u} (q : GradedQuiver I J)

def originalUnprependAtJunction (n : ℕ) (p : OriginalLengthWord q (n+1)) :
    OriginalWordJunction q n :=
  match h : p.val.arrows with
  | [] => by
      have hl : ([] : List J).length = n+1 := h ▸ p.property
      exact (Nat.succ_ne_zero n hl.symm).elim
  | a :: t => by
      have hl : (a :: t).length = n+1 := h ▸ p.property
      have hv : q.Composable p.val.start (a :: t) := h ▸ p.val.valid
      exact ⟨(a, ⟨⟨q.dst a, t, hv.2⟩, Nat.succ.inj hl⟩), rfl⟩

def originalJunctionEquiv (n : ℕ) : OriginalWordJunction q n ≃ OriginalLengthWord q (n+1) where
  toFun := originalPrependAtJunction q n
  invFun := originalUnprependAtJunction q n
  left_inv := by
    rintro ⟨⟨a, ⟨⟨v, w, hv⟩, hl⟩⟩, he⟩
    change q.dst a = v at he
    subst v
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rfl
  right_inv := by
    rintro ⟨⟨v, w, hv⟩, hl⟩
    change w.length = n+1 at hl
    cases w with
    | nil => exact (Nat.succ_ne_zero n hl.symm).elim
    | cons a t =>
        change q.src a = v ∧ q.Composable (q.dst a) t at hv
        have hs : q.src a = v := hv.1
        subst v
        apply Subtype.ext
        rfl

theorem originalJunctionEquiv_reads (n : ℕ) (z : OriginalWordJunction q n) :
    let P := (originalJunctionEquiv q n z).val
    P.start = q.src z.val.1 ∧
      P.arrows = z.val.1 :: z.val.2.val.arrows ∧
      finish q P.start P.arrows = originalWordFinish q n z.val.2 :=
  ⟨rfl, rfl, originalPrependAtJunction_finish q n z⟩

theorem originalJunctionEquiv_degree (n : ℕ) (z : OriginalWordJunction q n) :
    wordDegree q (originalJunctionEquiv q n z).val.arrows =
      q.deg z.val.1 + wordDegree q z.val.2.val.arrows := rfl

theorem originalJunctionEquiv_signed_degree (n : ℕ) (z : OriginalWordJunction q n) :
    Literal.degree I J q (originalJunctionEquiv q n z).val =
      -(q.deg z.val.1 : ℤ) + Literal.degree I J q z.val.2.val := by
  unfold Literal.degree
  rw [originalJunctionEquiv_degree]
  omega

variable {k : Type u} [Field k]

/-- Reindex actual coefficient functions by the original basis paths. -/
def originalJunctionCoeffEquiv (n : ℕ) :
    (OriginalWordJunction q n → k) ≃ₗ[k] (OriginalLengthWord q (n+1) → k) where
  toFun f p := f ((originalJunctionEquiv q n).symm p)
  invFun f z := f (originalJunctionEquiv q n z)
  left_inv f := by
    funext z
    exact congrArg f ((originalJunctionEquiv q n).symm_apply_apply z)
  right_inv f := by
    funext p
    exact congrArg f ((originalJunctionEquiv q n).apply_symm_apply p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem originalJunctionCoeffEquiv_single (n : ℕ) (z : OriginalWordJunction q n) (a : k) :
    originalJunctionCoeffEquiv q n (Pi.single z a) = Pi.single (originalJunctionEquiv q n z) a := by
  funext p
  let e := originalJunctionEquiv q n
  change (Pi.single z a : OriginalWordJunction q n → k) (e.symm p) =
    (Pi.single (e z) a : OriginalLengthWord q (n+1) → k) p
  by_cases h : p = e z
  · rw [h, e.symm_apply_apply]
    simp
  · have h' : e.symm p ≠ z := fun he => h ((e.apply_symm_apply p).symm.trans (congrArg e he))
    simp [h, h']

theorem originalJunctionCoeffEquiv_native_test (n : ℕ) (z : OriginalWordJunction q n)
    (p : OriginalLengthWord q (n+1)) :
    originalJunctionCoeffEquiv q n (Pi.single z (1 : k)) p =
      Literal.test k I J q (originalJunctionEquiv q n z).val p.val := by
  rw [originalJunctionCoeffEquiv_single, Literal.test]
  by_cases h : p = originalJunctionEquiv q n z
  · rw [h]
    simp
  · have h' : p.val ≠ (originalJunctionEquiv q n z).val := fun he => h (Subtype.ext he)
    simp [h, h']

#print axioms originalJunctionEquiv_reads
#print axioms originalJunctionEquiv_signed_degree
#print axioms originalJunctionCoeffEquiv_native_test
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
