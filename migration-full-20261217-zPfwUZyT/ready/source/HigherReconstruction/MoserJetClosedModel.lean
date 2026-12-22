import HigherReconstruction.MoserJetPairedAffine

/-! Realized paired jet points are an actual closed affine set; their
literal cyclic stabilizers are closed even in the ambient coordinate
space. Drop is polynomial on the same paired coordinates. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Set MvPolynomial
open HigherReconstruction.Moser.AffineZariski
variable {k X : Type*} [Field k] [Fintype X] {n m : ℕ}

abbrev PairTest (X : Type*) (n : ℕ) := PairIndex X n ⊕ PairIndex X n

def testValue (a : PairIndex X n → k) : PairTest X n → k
  | Sum.inl (Sum.inl i) => recode (faceLeft a) i - faceLeft a i
  | Sum.inl (Sum.inr i) => recode (faceRight a) i - faceRight a i
  | Sum.inr (Sum.inl i) => compCode (faceLeft a) (faceRight a) i - idCode i
  | Sum.inr (Sum.inr i) => compCode (faceRight a) (faceLeft a) i - idCode i

theorem expr_sub {A I : Type*} {c : A → I → k} {f g : A → k}
    (hf : Expression c f) (hg : Expression c g) : Expression c (fun a => f a - g a) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun a => by rw [map_sub,hp,hq]⟩

theorem test_expression (i : PairTest X n) :
    Expression (id : (PairIndex X n → k) → _) (fun a => testValue a i) := by
  have h0 (i : AutIndex X n) :
      Expression (id : (PairIndex X n → k) → _) (fun a => faceLeft a i) :=
    Expression.coord (Sum.inl i)
  have h1 (i : AutIndex X n) :
      Expression (id : (PairIndex X n → k) → _) (fun a => faceRight a i) :=
    Expression.coord (Sum.inr i)
  rcases i with (i|i)|(i|i)
  · exact expr_sub (recode_expression faceLeft id h0 i) (h0 i)
  · exact expr_sub (recode_expression faceRight id h1 i) (h1 i)
  · exact expr_sub (compCode_expression faceLeft faceRight id h0 h1 i) (Expression.const _)
  · exact expr_sub (compCode_expression faceRight faceLeft id h1 h0 i) (Expression.const _)

omit [Fintype X] in
theorem tests_iff (a : PairIndex X n → k) :
    pairEquations a ↔ ∀ j, testValue a j = 0 := by
  constructor
  · intro h j
    obtain ⟨h0,h1,h2,h3⟩ := h
    rcases j with (i|i)|(i|i)
    · exact sub_eq_zero.mpr (h0 i)
    · exact sub_eq_zero.mpr (h1 i)
    · exact sub_eq_zero.mpr (h2 i)
    · exact sub_eq_zero.mpr (h3 i)
  · intro h
    exact ⟨fun i => sub_eq_zero.mp (h (Sum.inl (Sum.inl i))),
      fun i => sub_eq_zero.mp (h (Sum.inl (Sum.inr i))),
      fun i => sub_eq_zero.mp (h (Sum.inr (Sum.inl i))),
      fun i => sub_eq_zero.mp (h (Sum.inr (Sum.inr i)))⟩

theorem paired_closed_model :
    ∃ P : Set (MvPolynomial (PairIndex X n) k),
      range (pairCoordinates (k:=k) (X:=X) n) = zeroSet P := by
  choose p hp using test_expression (k:=k) (X:=X) (n:=n)
  refine ⟨range p,?_⟩
  ext a
  rw [pair_iff,tests_iff]
  constructor
  · intro h q hq
    obtain ⟨j,rfl⟩ := hq
    exact (hp j a).trans (h j)
  · intro h j
    exact (hp j a).symm.trans (h (p j) ⟨j,rfl⟩)

theorem stabilizer_closed_model (C : CyclicJet k X n) :
    ∃ P : Set (MvPolynomial (PairIndex X n) k),
      pairCoordinates n '' (cyclicStab C : Set (JetAut k X n)) = zeroSet P := by
  obtain ⟨P,eP⟩ := paired_closed_model (k:=k) (X:=X) (n:=n)
  obtain ⟨Q,eQ⟩ := fixedCyclic_polynomial C
  refine ⟨P∪Q,?_⟩
  rw [eQ, Set.image_preimage_eq_inter_range, eP]
  ext a
  constructor
  · rintro ⟨hQ,hP⟩ p (hp|hp)
    · exact hP p hp
    · exact hQ p hp
  · intro h
    exact ⟨fun p hp => h p (Or.inr hp),fun p hp => h p (Or.inl hp)⟩

theorem pairedDrop_expressions (h : n ≤ m) (i : PairIndex X n) :
    Expression (pairCoordinates (k:=k) (X:=X) m)
      (fun a => pairCoordinates n (JetAut.drop h a) i) := by
  cases i with
  | inl i => exact expression_rename _ Sum.inl (dropCoordinates h i)
  | inr i =>
    obtain ⟨p,hp⟩ := dropCoordinates (k:=k) h i
    apply expression_rename _ Sum.inr
    exact ⟨p,fun a => (hp a⁻¹).trans (by simp only [pairCoordinates, Sum.elim_inr, map_inv])⟩

#print axioms paired_closed_model
#print axioms stabilizer_closed_model
#print axioms pairedDrop_expressions

end HigherReconstruction.Moser.InverseLimit
