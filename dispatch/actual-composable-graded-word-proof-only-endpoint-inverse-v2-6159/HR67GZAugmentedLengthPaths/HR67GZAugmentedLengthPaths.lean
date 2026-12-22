import HigherReconstruction.GZLiteralFiniteCut

/-! The original endpoint-labelled length cut of the completed quiver
word chart. A split is on the same composable path, not on arbitrary
words. No projection away from the free vertex is used. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg
open scoped Classical
universe u
variable {I J : Type u} (q : GradedQuiver I J)

abbrev EndpointArrow (i j : I) := {a : J // q.src a = i ∧ q.dst a = j}

abbrev EndpointLengthPath (n : ℕ) (i j : I) :=
  {p : q.Path // p.arrows.length = n ∧ p.start = i ∧ finish q p.start p.arrows = j}

/-- One fixed intermediate label in the first-letter decomposition. -/
abbrev FirstEndpointPiece (n : ℕ) (i m j : I) :=
  {p : EndpointLengthPath q (n+1) i j // Option.map q.dst p.val.arrows.head? = some m}

def prependEndpoint (n : ℕ) (i m j : I) (a : EndpointArrow q i m)
    (p : EndpointLengthPath q n m j) : FirstEndpointPiece q n i m j := by
  have ha : q.dst a.val = p.val.start := a.property.2.trans p.property.2.1.symm
  have hv : q.Composable (q.dst a.val) p.val.arrows := ha.symm ▸ p.val.valid
  have hf : finish q (q.dst a.val) p.val.arrows = j := ha.symm ▸ p.property.2.2
  refine ⟨⟨⟨i, a.val :: p.val.arrows, ⟨a.property.1, hv⟩⟩,
    ⟨congrArg Nat.succ p.property.1, rfl, hf⟩⟩, ?_⟩
  exact congrArg some a.property.2

def unprependEndpoint (n : ℕ) (i m j : I) (p : FirstEndpointPiece q n i m j) :
    EndpointArrow q i m × EndpointLengthPath q n m j :=
  match h : p.val.val.arrows with
  | [] => by
      have hl : ([] : List J).length = n+1 := h ▸ p.val.property.1
      exact (Nat.succ_ne_zero n hl.symm).elim
  | a :: t => by
      have hl : (a :: t).length = n+1 := h ▸ p.val.property.1
      have hv : q.Composable p.val.val.start (a :: t) := h ▸ p.val.val.valid
      have hf : finish q p.val.val.start (a :: t) = j := h ▸ p.val.property.2.2
      have hm : Option.map q.dst (a :: t).head? = some m := h ▸ p.property
      have he : q.dst a = m := Option.some.inj hm
      exact ⟨⟨a, hv.1.trans p.val.property.2.1, he⟩,
        ⟨⟨m, t, he ▸ hv.2⟩, Nat.succ.inj hl, rfl, he ▸ hf⟩⟩

def firstEndpointEquiv (n : ℕ) (i m j : I) :
    EndpointArrow q i m × EndpointLengthPath q n m j ≃ FirstEndpointPiece q n i m j where
  toFun z := prependEndpoint q n i m j z.1 z.2
  invFun := unprependEndpoint q n i m j
  left_inv := by
    rintro ⟨⟨a, ⟨hs, ht⟩⟩, ⟨⟨v, w, hv⟩, ⟨hl, hstart, hf⟩⟩⟩
    change v = m at hstart
    subst v
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl
  right_inv := by
    rintro ⟨⟨⟨v, w, hv⟩, ⟨hl, hs, hf⟩⟩, hm⟩
    change v = i at hs
    subst v
    change w.length = n+1 at hl
    cases w with
    | nil => exact (Nat.succ_ne_zero n hl.symm).elim
    | cons a t =>
        apply Subtype.ext
        apply Subtype.ext
        rfl

theorem firstEndpointEquiv_reads (n : ℕ) (i m j : I) (a : EndpointArrow q i m)
    (p : EndpointLengthPath q n m j) :
    let P := (firstEndpointEquiv q n i m j (a,p)).val.val
    P.start = i ∧ P.arrows = a.val :: p.val.arrows ∧ finish q P.start P.arrows = j :=
  ⟨rfl, rfl, (firstEndpointEquiv q n i m j (a,p)).val.property.2.2⟩

theorem endpointLengthPaths_finite [Fintype I] [Fintype J] (n : ℕ) (i j : I) :
    Finite (EndpointLengthPath q n i j) := by
  letI : Finite (Literal.Short q n) := Literal.finite_short q n
  let f : EndpointLengthPath q n i j → Literal.Short q n :=
    fun p => ⟨p.val, le_of_eq p.property.1⟩
  apply Finite.of_injective f
  intro p p' h
  exact Subtype.ext (congrArg (fun z : Literal.Short q n => z.val) h)

def endpointEmptyWord (i : I) : EndpointLengthPath q 0 i i :=
  ⟨⟨i, [], trivial⟩, rfl, rfl, rfl⟩

theorem endpointLengthZero_same_mark (i j : I) (p : EndpointLengthPath q 0 i j) : i = j := by
  have hp : p.val.arrows = [] := List.length_eq_zero_iff.mp p.property.1
  have hf := p.property.2.2
  rw [hp] at hf
  exact p.property.2.1.symm.trans hf

#print axioms firstEndpointEquiv
#print axioms firstEndpointEquiv_reads
#print axioms endpointLengthPaths_finite
#print axioms endpointLengthZero_same_mark
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
