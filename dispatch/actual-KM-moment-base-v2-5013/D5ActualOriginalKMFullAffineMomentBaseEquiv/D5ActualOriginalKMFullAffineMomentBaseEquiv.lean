import D5ActualCBHAffineTracePolynomialEquiv
import D5ActualOriginalKMFiniteMomentPolynomialIso

/-! Match the entire affine CBH coordinate ring to the exact
original Cartan base while reading all six genuinely chosen
moment coefficients, including the extending one. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalKMFullAffineMomentBaseEquiv : ActualCBHAffineTraceBase K ≃+* OriginalParameters K :=
  (actualCBHTraceEliminateEquiv K).trans (originalKMFiniteMomentEquiv K)

theorem originalKMFullAffineMomentBaseEquiv_reads (v : Option (Fin 5)) :
    originalKMFullAffineMomentBaseEquiv K (actualCBHTraceClass K (MvPolynomial.X v)) =
      originalKMExtendedMoment K v := by
  change originalKMFiniteMomentEquiv K
    (actualCBHTraceEliminateEquiv K (actualCBHTraceClass K (MvPolynomial.X v))) = _
  rw [actualCBHTraceEliminateEquiv_reads]
  cases v with
  | some j => exact originalKMFiniteMomentEquiv_reads K j
  | none =>
    let f : OriginalParameters K →+* OriginalParameters K :=
      (originalKMFiniteMomentEquiv K).toRingHom
    change f (-(actualD5FiniteTraceSum (MvPolynomial.X : Fin 5 → OriginalParameters K))) =
      originalKMExtendedMoment K none
    rw [map_neg, actualD5FiniteTraceSum_map f]
    have hf : f ∘ (MvPolynomial.X : Fin 5 → OriginalParameters K) =
        (fun j : Fin 5 => originalKMExtendedMoment K (some j)) :=
      funext (originalKMFiniteMomentEquiv_reads K)
    rw [hf]
    let z := actualD5FiniteTraceSum (fun j => originalKMExtendedMoment K (some j))
    have ht : originalKMExtendedMoment K none + z = 0 :=
      actualD5AffineMoment_traceExpanded (MvPolynomial.X : Weyl.Vec (OriginalParameters K))
    calc
      _ = 0 - z := (zero_sub _).symm
      _ = (originalKMExtendedMoment K none + z) - z := congrArg (· - z) ht.symm
      _ = _ := add_sub_cancel_right _ _

#print axioms originalKMFullAffineMomentBaseEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
