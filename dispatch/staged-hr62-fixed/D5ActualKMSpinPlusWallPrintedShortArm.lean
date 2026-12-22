import D5ActualKMSpinPlusWallParameter
import D5ActualOriginalKMFullAffineMomentBaseEquiv

/-! In the frozen traversal convention the sum b₄+b₅ belongs to
the printed short vertex e₋. This tests both short coefficients
on the very same original wall and affine trace quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase HROriginalKMOriginalWireArcScalarSquare
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallTraceRead : ActualCBHAffineTraceBase K →+* ActualKMSpinPlusWallBase K :=
  (actualKMSpinPlusWallRead K).comp (originalKMFullAffineMomentBaseEquiv K).toRingHom

theorem actualKMSpinPlusWallTraceRead_printedShortMinus :
    actualKMSpinPlusWallTraceRead K (actualCBHTraceClass K (MvPolynomial.X (some (4 : Fin 5)))) = 0 := by
  change actualKMSpinPlusWallRead K
    (originalKMFullAffineMomentBaseEquiv K (actualCBHTraceClass K (MvPolynomial.X (some (4 : Fin 5))))) = 0
  rw [originalKMFullAffineMomentBaseEquiv_reads, ← actualKMSpinPlusWallEquation_moment]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [actualKMSpinPlusWallIdeal]))

private def spinPlusWallShortArmTest (j : Fin 5) : K :=
  if j = 3 then 1 else if j = 4 then -1 else 0

private theorem spinPlusWallShortArmTest_three :
    spinPlusWallShortArmTest K (3 : Fin 5) = 1 := by simp [spinPlusWallShortArmTest]

private theorem spinPlusWallShortArmTest_four :
    spinPlusWallShortArmTest K (4 : Fin 5) = -1 := by
  have h : (4 : Fin 5) ≠ 3 := by decide
  simp [spinPlusWallShortArmTest, h]

def actualKMSpinPlusWallShortArmTest : ActualKMSpinPlusWallBase K →+* K := by
  let p : OriginalParameters K →+* K := MvPolynomial.eval (spinPlusWallShortArmTest K)
  have h : p (actualKMSpinPlusWallEquation K) = 0 := by
    change p ((MvPolynomial.X (3 : Fin 5) : OriginalParameters K) + MvPolynomial.X (4 : Fin 5)) = 0
    rw [map_add]
    change spinPlusWallShortArmTest K (3 : Fin 5) + spinPlusWallShortArmTest K (4 : Fin 5) = 0
    rw [spinPlusWallShortArmTest_three, spinPlusWallShortArmTest_four, add_neg_cancel]
  exact Ideal.Quotient.lift _ p (fun a ha => by
    have hh : actualKMSpinPlusWallIdeal K ≤ RingHom.ker p := by
      apply Ideal.span_le.mpr
      intro b hb
      exact RingHom.mem_ker.mpr ((congrArg p (Set.mem_singleton_iff.mp hb)).trans h)
    exact RingHom.mem_ker.mp (hh ha))

theorem actualKMSpinPlusWallTraceRead_printedShortPlus_test :
    actualKMSpinPlusWallShortArmTest K
      (actualKMSpinPlusWallTraceRead K (actualCBHTraceClass K (MvPolynomial.X (some (3 : Fin 5))))) = 2 := by
  change actualKMSpinPlusWallShortArmTest K
    (actualKMSpinPlusWallRead K
      (originalKMFullAffineMomentBaseEquiv K (actualCBHTraceClass K (MvPolynomial.X (some (3 : Fin 5)))))) = _
  rw [originalKMFullAffineMomentBaseEquiv_reads]
  change MvPolynomial.eval (spinPlusWallShortArmTest K)
    ((MvPolynomial.X (3 : Fin 5) : OriginalParameters K) - MvPolynomial.X (4 : Fin 5)) = 2
  rw [map_sub]
  change spinPlusWallShortArmTest K (3 : Fin 5) - spinPlusWallShortArmTest K (4 : Fin 5) = 2
  rw [spinPlusWallShortArmTest_three, spinPlusWallShortArmTest_four]
  ring

theorem actualKMSpinPlusWallTraceRead_printedShortPlus_ne_zero [CharZero K] :
    actualKMSpinPlusWallTraceRead K (actualCBHTraceClass K (MvPolynomial.X (some (3 : Fin 5)))) ≠ 0 := by
  intro h
  have e := congrArg (fun a => actualKMSpinPlusWallShortArmTest K a) h
  rw [actualKMSpinPlusWallTraceRead_printedShortPlus_test, map_zero] at e
  exact two_ne_zero e

#print axioms actualKMSpinPlusWallTraceRead_printedShortMinus
#print axioms actualKMSpinPlusWallTraceRead_printedShortPlus_test
#print axioms actualKMSpinPlusWallTraceRead_printedShortPlus_ne_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
