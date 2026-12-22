import HigherReconstruction.MoserJetAlgebraicPoints

/-! The literal paired generator-coordinate range is an affine
polynomial zero set. Its points satisfy compatibility of recovered
coordinates and the two inverse identities on generators. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Set MvPolynomial
open HigherReconstruction.Moser.AffineZariski
variable {k X : Type*} [Field k] [Fintype X] {n : ℕ}

def faceLeft (a : PairIndex X n → k) (i : AutIndex X n) : k := a (Sum.inl i)
def faceRight (a : PairIndex X n → k) (i : AutIndex X n) : k := a (Sum.inr i)

def recode (a : AutIndex X n → k) (i : AutIndex X n) : k :=
  coefficientMap n (assignment a i.1) i.2

def compCode (a b : AutIndex X n → k) (i : AutIndex X n) : k :=
  coefficientMap n ((coordinateEndo a).run (assignment b i.1)) i.2

def idCode (i : AutIndex X n) : k :=
  coefficientMap n (trunc n (letter k i.1)) i.2

def pairEquations (a : PairIndex X n → k) : Prop :=
  (∀ i, recode (faceLeft a) i = faceLeft a i) ∧
  (∀ i, recode (faceRight a) i = faceRight a i) ∧
  (∀ i, compCode (faceLeft a) (faceRight a) i = idCode i) ∧
  (∀ i, compCode (faceRight a) (faceLeft a) i = idCode i)

omit [Fintype X] in
theorem compCode_assign (a b : AutIndex X n → k) (i : AutIndex X n) :
    compCode a b i = coefficientMap n (((coordinateEndo a).comp (coordinateEndo b)).assign i.1) i.2 := by
  unfold compCode
  rw [← coordinateEndo_assign b i.1]
  rfl

omit [Fintype X] in
theorem pair_iff (a : PairIndex X n → k) :
    a ∈ range (pairCoordinates (k:=k) (X:=X) n) ↔ pairEquations a := by
  constructor
  · rintro ⟨g,rfl⟩
    change (∀ i, recode (autCoordinates n g) i = autCoordinates n g i) ∧
      (∀ i, recode (autCoordinates n g⁻¹) i = autCoordinates n g⁻¹ i) ∧
      (∀ i, compCode (autCoordinates n g) (autCoordinates n g⁻¹) i = idCode i) ∧
      (∀ i, compCode (autCoordinates n g⁻¹) (autCoordinates n g) i = idCode i)
    refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
    · unfold recode autCoordinates; rw [decode_assignment]
    · unfold recode autCoordinates; rw [decode_assignment]
    · rw [compCode_assign]
      unfold autCoordinates
      rw [decode_endo, decode_endo]
      exact congrArg (fun f : JetAut k X n => coefficientMap n (f.val.assign i.1) i.2)
        (mul_inv_cancel g)
    · rw [compCode_assign]
      unfold autCoordinates
      rw [decode_endo, decode_endo]
      exact congrArg (fun f : JetAut k X n => coefficientMap n (f.val.assign i.1) i.2)
        (inv_mul_cancel g)
  · intro h
    let F := coordinateEndo (faceLeft a)
    let G := coordinateEndo (faceRight a)
    have eFG : F.comp G = JetEndo.ident k X n := by
      apply JetEndo.generator_ext
      intro x
      apply coefficient_injective n
      funext i
      exact (compCode_assign (faceLeft a) (faceRight a) (x,i)).symm.trans (h.2.2.1 (x,i))
    have eGF : G.comp F = JetEndo.ident k X n := by
      apply JetEndo.generator_ext
      intro x
      apply coefficient_injective n
      funext i
      exact (compCode_assign (faceRight a) (faceLeft a) (x,i)).symm.trans (h.2.2.2 (x,i))
    have lr : Function.LeftInverse G.run F.run :=
      fun p => congrArg (fun H : JetEndo k X n => H.run p) eGF
    have rl : Function.LeftInverse F.run G.run :=
      fun p => congrArg (fun H : JetEndo k X n => H.run p) eFG
    let f : JetAut k X n := ⟨F,lr.injective,rl.surjective⟩
    let g : JetAut k X n := ⟨G,rl.injective,lr.surjective⟩
    have ef : f*g = 1 := by
      apply JetAut.ext_run
      exact rl
    have eg : g = f⁻¹ := by
      rw [← one_mul g, ← inv_mul_cancel f, mul_assoc, ef, mul_one]
    refine ⟨f,?_⟩
    funext i
    cases i with
    | inl i =>
      change coefficientMap n (F.assign i.1) i.2 = faceLeft a i
      rw [coordinateEndo_assign]
      exact h.1 i
    | inr i =>
      change coefficientMap n ((f⁻¹).val.assign i.1) i.2 = faceRight a i
      rw [← eg]
      change coefficientMap n (G.assign i.1) i.2 = faceRight a i
      rw [coordinateEndo_assign]
      exact h.2.1 i

theorem recode_expression (d : A → AutIndex X n → k) (c : A → I → k)
    (h : ∀ i, Expression c (fun a => d a i)) (i : AutIndex X n) :
    Expression c (fun a => recode (d a) i) :=
  assignment_expressed d h i.1 i.2

theorem compCode_expression (d e : A → AutIndex X n → k) (c : A → I → k)
    (hd : ∀ i, Expression c (fun a => d a i)) (he : ∀ i, Expression c (fun a => e a i))
    (i : AutIndex X n) :
    Expression c (fun a => compCode (d a) (e a) i) := by
  apply jetVariable_polynomial (fun a => coordinateEndo (d a))
    _ (fun a => assignment (e a) i.1) (assignment_expressed e he i.1) i.2
  intro x
  simpa only [coordinateEndo_assign] using assignment_expressed d hd x

#print axioms pair_iff
#print axioms compCode_expression

end HigherReconstruction.Moser.InverseLimit
