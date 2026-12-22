import HigherReconstruction.DiagonalBRTVPrintedDegreePhase31
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! Exact typed comparison with the printed BRTV commutator, not
just a parity sketch. As written it obeys source-first Leibniz; the
Koszul swap is required before use as a target-first operation.
The same literal D, same matrix entries and same closed 0 maps
are used throughout. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
variable (φ : k →+* A) {F : A}
variable {Q R S : Label F} {n m j : ℤ}
set_option maxRecDepth 4300

def brtvPrintedLiteralD31 (x : ((literal φ F).dg.hom Q R).X n) :
    ((literal φ F).dg.hom Q R).X (n+1) :=
  -twist n (((literal φ F).dg.hom Q R).d n x)

def brtvPrintedLiteralMul31 (e : n+m=j)
    (y : ((literal φ F).dg.hom R S).X n) (x : ((literal φ F).dg.hom Q R).X m) :
    ((literal φ F).dg.hom Q S).X j :=
  if n % 2 = 1 ∧ m % 2 = 1 then -((literal φ F).dg.m e y x)
  else (literal φ F).dg.m e y x

private theorem brtvLiteralRawNeg31 (x : ((literal φ F).dg.hom Q R).X n) :
    raw φ (-x) = -raw φ x := rfl

theorem brtvPrintedLiteralD_matrix31 (x : ((literal φ F).dg.hom Q R).X n) :
    raw φ (brtvPrintedLiteralD31 φ x) =
      raw φ x * Q.down.D - twist n (R.down.D * raw φ x) := by
  by_cases hn : n % 2 = 0
  · simp only [brtvPrintedLiteralD31,twist,hn,if_true,brtvLiteralRawNeg31,entry_d,neg_sub]
  · simp only [brtvPrintedLiteralD31,twist,hn,if_false,neg_neg,entry_d,sub_neg_eq_add,add_comm]

theorem brtvPrintedLiteralMul_matrix31 (e : n+m=j)
    (y : ((literal φ F).dg.hom R S).X n) (x : ((literal φ F).dg.hom Q R).X m) :
    raw φ (brtvPrintedLiteralMul31 φ e y x) =
      if n % 2 = 1 ∧ m % 2 = 1 then -(raw φ y * raw φ x) else raw φ y * raw φ x := by
  by_cases h : n % 2 = 1 ∧ m % 2 = 1
  · simp only [brtvPrintedLiteralMul31,if_pos h,brtvLiteralRawNeg31,entry_mul]
  · simp only [brtvPrintedLiteralMul31,if_neg h,entry_mul]

theorem brtvPrintedLiteralD_rephase31 (x : ((literal φ F).dg.hom Q R).X n) :
    brtvDegreePhase31 (n+1) (brtvPrintedLiteralD31 φ x) =
      ((literal φ F).dg.hom Q R).d n (brtvDegreePhase31 n x) := by
  rw [brtvPrintedLiteralD31,brtvDegreePhase_step31]
  by_cases h : n % 4 = 1 ∨ n % 4 = 2 <;> simp [brtvDegreePhase31,h]

theorem brtvPrintedLiteralMul_rephase31 (e : n+m=j)
    (y : ((literal φ F).dg.hom R S).X n) (x : ((literal φ F).dg.hom Q R).X m) :
    brtvDegreePhase31 j (brtvPrintedLiteralMul31 φ e y x) =
      (literal φ F).dg.m e (brtvDegreePhase31 n y) (brtvDegreePhase31 m x) := by
  subst j
  have hs := Int.add_emod n m 4
  have hn₂ : n % 2 = (n % 4) % 2 := by omega
  have hm₂ : m % 2 = (m % 4) % 2 := by omega
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hn with hn|hn|hn|hn <;> rcases hm with hm|hm|hm|hm <;>
    simp [brtvDegreePhase31,brtvPrintedLiteralMul31,hs,hn₂,hm₂,hn,hm]

theorem brtvPrintedLiteralIdentity_rephase31 (Q : Label F) :
    brtvDegreePhase31 0 ((literal φ F).dg.id Q) = (literal φ F).dg.id Q :=
  brtvDegreePhase_zero31 _

#print axioms brtvPrintedLiteralD_matrix31
#print axioms brtvPrintedLiteralMul_matrix31
#print axioms brtvPrintedLiteralD_rephase31
#print axioms brtvPrintedLiteralMul_rephase31
#print axioms brtvPrintedLiteralIdentity_rephase31
end HigherReconstruction.PointRecovery.Morita.Z2
end
