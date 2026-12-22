import D5GeoActualCBHTraceEquationTransport
import D5GeoActualCartanDeformationFibrePointwiseIff

/-! Exact point evaluation of the transported literal equation and
of the original labelled affine trace variables. This only evaluates
the equation; no CBH corner is identified by this specialization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl

universe u v
variable (K : Type u) [Field K] [CharZero K]

def originalCBHTracePointEval (b : Vec K) : ActualCBHAffineTraceBase K →+* K :=
  (actualCartanParameterEval b).comp (originalCBHTraceToKMRead K)

theorem originalCBHTracePointEval_cartan (b : Vec K) (j : Index) :
    originalCBHTracePointEval K b (originalCBHTraceCartanRead K j) = b j := by
  change actualCartanParameterEval b
    (originalKMFullAffineMomentBaseAlgEquiv K (originalCBHTraceCartanRead K j)) = b j
  rw [originalCBHTraceCartanRead_toKM, actualCartanParameterEval_root]

theorem originalCBHTracePointEval_moment (b : Vec K) (v : Option (Fin 5)) :
    originalCBHTracePointEval K b (actualCBHTraceClass K (MvPolynomial.X v)) =
      actualD5AffineMoment b v := by
  rw [← originalCBHTraceCartanRead_moments, actualD5AffineMoment_map]
  have h : originalCBHTracePointEval K b ∘ originalCBHTraceCartanRead K = b :=
    funext (originalCBHTracePointEval_cartan K b)
  rw [h]

theorem originalCBHTracePointEval_equation (b : Vec K) :
    MvPolynomial.map (originalCBHTracePointEval K b) (originalCBHTraceLiteralEquation K) =
      ActualCartanFibrePolynomial b := by
  rw [originalCBHTracePointEval, ← MvPolynomial.map_map,
    originalCBHTraceLiteralEquation_toKM, actualCartanUniversalEquation_eval]

def originalCBHTraceCoefficientPoint (b : Vec K) : Fin 5 → K :=
  fun j => originalCBHTracePointEval K b (originalCBHTraceCoefficientRead K (MvPolynomial.X j))

theorem originalCBHTraceCoefficientPoint_reads (b : Vec K) :
    originalCBHTraceCoefficientPoint K b = actualD5DeformationCoordinates b := by
  funext j
  rw [originalCBHTraceCoefficientPoint, originalCBHTraceCoefficientRead_X,
    ← actualD5DeformationCoordinates_map]
  exact congrArg (fun v : Vec K => actualD5DeformationCoordinates v j)
    (funext (originalCBHTracePointEval_cartan K b))

theorem originalCBHTraceCoefficientPoint_eq_iff_proj {B : Type v} (Q : QuotientMap K B)
    {b c : Vec K} :
    originalCBHTraceCoefficientPoint K b = originalCBHTraceCoefficientPoint K c ↔ Q.proj b = Q.proj c := by
  rw [originalCBHTraceCoefficientPoint_reads, originalCBHTraceCoefficientPoint_reads]
  exact Q.actualD5DeformationCoordinates_eq_iff_proj

#print axioms originalCBHTracePointEval_cartan
#print axioms originalCBHTracePointEval_moment
#print axioms originalCBHTracePointEval_equation
#print axioms originalCBHTraceCoefficientPoint_reads
#print axioms originalCBHTraceCoefficientPoint_eq_iff_proj
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
