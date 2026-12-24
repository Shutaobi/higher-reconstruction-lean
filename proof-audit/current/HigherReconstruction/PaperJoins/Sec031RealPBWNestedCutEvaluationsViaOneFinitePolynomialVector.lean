import HigherReconstruction.PaperJoins.Sec031TrueOriginalUniformPBWSupportOnAllLaurentRows
import Mathlib.Algebra.MvPolynomial.Eval

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open scoped Classical BigOperators

section coefficient
variable {R T S U : Type} [CommRing R] [CommRing T]

/-- Original free PBW coefficient vector, specializing only the coefficients. -/
def physicalPBWCoefficientChange31 (e : R→+*T) : (S→₀R) →+ (S→₀T) :=
  Finsupp.mapRange.addMonoidHom e.toAddMonoidHom

theorem physicalPBWCoefficientChange_at31 (e : R→+*T) (h : S→₀R) (i : S) :
    physicalPBWCoefficientChange31 e h i=e (h i) := rfl

theorem physicalPBWCoefficientChange_smul31 (e : R→+*T) (p : R) (h : S→₀R) :
    physicalPBWCoefficientChange31 e (p • h)=e p • physicalPBWCoefficientChange31 e h := by
  ext i
  simp only [physicalPBWCoefficientChange_at31,Finsupp.smul_apply,smul_eq_mul,map_mul]

private theorem physicalPBWCoefficientChange_single31 (e : R→+*T) (s : S) (r : R) :
    physicalPBWCoefficientChange31 e (Finsupp.single s r)=Finsupp.single s (e r) :=
  Finsupp.mapRange_single (hf := e.toAddMonoidHom.map_zero)

/-- Specialization commutes with the VERY SAME Finsupp.linearCombination
inside an actual Clifford brace cut. Only finitely many coefficient
vectors occur, without any finiteness assumption on the PBW label type. -/
theorem physical_BPW_nested_cut_evaluation31 (e : R→+*T) (G : S→(U→₀R)) (H : S→₀R) :
    physicalPBWCoefficientChange31 e (Finsupp.linearCombination R G H)=
      Finsupp.linearCombination T (fun v=>physicalPBWCoefficientChange31 e (G v))
        (physicalPBWCoefficientChange31 e H) := by
  induction H using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a r =>
    rw [Finsupp.linearCombination_single,physicalPBWCoefficientChange_smul31,
      physicalPBWCoefficientChange_single31,Finsupp.linearCombination_single]
end coefficient

section grid
variable {J S B k : Type} [Fintype B] [DecidableEq B] [Field k]

/-- The ACTUAL graph cardinal factor, with an arbitrary polynomial plugged in
for the ground period. No power-series expansions or division by a period. -/
def actualPolynomialCardinalOfGround31 (d : ℕ) (i : Fin (d+1))
    (u : MvPolynomial J k) : MvPolynomial J k :=
  ∏ h : Fin (d+1),if h=i then 1 else
    (u-MvPolynomial.C (h.val:k))*MvPolynomial.C (((i.val:k)-(h.val:k))⁻¹)

private theorem actualPolynomialCardinal_eval31 (d : ℕ) (a : Fin (d+1))
    (u : MvPolynomial J k) (v : J→k) :
    MvPolynomial.eval v (actualPolynomialCardinalOfGround31 d a u)=
      graphNodeWeight31 d a (MvPolynomial.eval v u) := by
  classical
  rw [actualPolynomialCardinalOfGround31,map_prod,graphNodeWeight31]
  apply Finset.prod_congr rfl
  intro h _
  by_cases e : h=a
  · simp [e]
  · simp [e,div_eq_mul_inv]

/-- A SINGLE finite PBW vector with polynomial coefficients. All parameter
substitutions, e.g. a merged period (Σβ)/2+r, now stay in the original
sample span. The values F(node) are the literal vector samples. -/
def actualPBWGridPolynomialCarrier31 (d : ℕ) (F : (B→ℤ)→(S→₀k))
    (z : B→MvPolynomial J k) : S→₀ MvPolynomial J k :=
  ∑ b : (B → Fin (d+1)),(∏ i,actualPolynomialCardinalOfGround31 d (b i) (z i)) •
    physicalPBWCoefficientChange31 MvPolynomial.C (F (fun i=>(b i).val))

private theorem actualPBWEvalConstants31 (t : J→k) (u : S→₀k) :
    physicalPBWCoefficientChange31 (MvPolynomial.eval t)
      (physicalPBWCoefficientChange31 MvPolynomial.C u)=u := by
  ext a
  simp only [physicalPBWCoefficientChange_at31,MvPolynomial.eval_C]

theorem actual_grid_polynomial_vector_evaluates_as_original31 (d : ℕ)
    (F : (B→ℤ)→(S→₀k)) (z : B→MvPolynomial J k) (t : J→k) :
    physicalPBWCoefficientChange31 (MvPolynomial.eval t) (actualPBWGridPolynomialCarrier31 d F z)=
      original_grid_vector_extension31 d F (fun i=>MvPolynomial.eval t (z i)) := by
  classical
  rw [actualPBWGridPolynomialCarrier31,map_sum,original_grid_vector_extension31]
  apply Finset.sum_congr rfl
  intro b _
  rw [physicalPBWCoefficientChange_smul31,map_prod,actualPBWEvalConstants31]
  simp only [actualPolynomialCardinal_eval31]

/-- Evaluate the finite polynomial INNER vector and every OUTER coefficient
vector on the very same parameters after using two different original
ground tuples. This applies to any arities, any exponents, and all PBW
labels, not just to a selected scalar sample. -/
theorem actual_nested_original_two_grids_same_parameter31
    {C T : Type} [Fintype C] [DecidableEq C]
    (di do' : ℕ) (F : (B→ℤ)→(S→₀k)) (G : S→(C→ℤ)→(T→₀k))
    (zi : B→MvPolynomial J k) (zo : S→C→MvPolynomial J k) (t : J→k) :
    physicalPBWCoefficientChange31 (MvPolynomial.eval t)
      (Finsupp.linearCombination (MvPolynomial J k)
        (fun v=>actualPBWGridPolynomialCarrier31 do' (G v) (zo v))
        (actualPBWGridPolynomialCarrier31 di F zi)) =
      Finsupp.linearCombination k
        (fun v=>original_grid_vector_extension31 do' (G v) (fun i=>MvPolynomial.eval t (zo v i)))
        (original_grid_vector_extension31 di F (fun i=>MvPolynomial.eval t (zi i))) := by
  rw [physical_BPW_nested_cut_evaluation31]
  simp only [actual_grid_polynomial_vector_evaluates_as_original31]
end grid

#print axioms physical_BPW_nested_cut_evaluation31
#print axioms actual_grid_polynomial_vector_evaluates_as_original31
#print axioms actual_nested_original_two_grids_same_parameter31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
