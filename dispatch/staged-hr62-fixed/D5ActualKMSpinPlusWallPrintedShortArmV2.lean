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
  have h : actualKMSpinPlusWallEquation K ∈ Ideal.span ({actualKMSpinPlusWallEquation K} : Set (OriginalParameters K)) :=
    Ideal.subset_span (Set.mem_singleton _)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

theorem actualKMSpinPlusWallTraceRead_printedShortPlus :
    actualKMSpinPlusWallTraceRead K (actualCBHTraceClass K (MvPolynomial.X (some (3 : Fin 5)))) =
      actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5)) +
        actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5)) := by
  change actualKMSpinPlusWallRead K
    (originalKMFullAffineMomentBaseEquiv K (actualCBHTraceClass K (MvPolynomial.X (some (3 : Fin 5))))) = _
  rw [originalKMFullAffineMomentBaseEquiv_reads]
  change actualKMSpinPlusWallRead K
    ((MvPolynomial.X (3 : Fin 5) : OriginalParameters K) - MvPolynomial.X (4 : Fin 5)) = _
  rw [map_sub, actualKMSpinPlusWall_opposite, sub_neg_eq_add]

#print axioms actualKMSpinPlusWallTraceRead_printedShortMinus
#print axioms actualKMSpinPlusWallTraceRead_printedShortPlus
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
