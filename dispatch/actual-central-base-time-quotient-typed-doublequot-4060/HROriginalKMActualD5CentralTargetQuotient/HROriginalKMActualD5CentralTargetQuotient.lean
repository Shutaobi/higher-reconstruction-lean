import HROriginalKMActualD5CentralEquation

/-! The quotient of the actual completed target by the actual image
of t, compared to the normalized central equation in the same
ambient cut. Both quotient operations are read back on every element
of the original formal ambient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open GenericDoubleRoot Singular Weyl
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

def originalD5TargetTimeIdeal : Ideal (Local.BaseRing c) :=
  Ideal.span {Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.X V.t)}

def originalD5CentralAmbientEquationIdeal (K : Type u) [Field K] :
    Ideal (S K ⧸ originalD5TimeIdeal K) :=
  Ideal.span {Ideal.Quotient.mk (originalD5TimeIdeal K) (canonicalD5CentralEquation (K := K))}

omit [CharZero K] in
private theorem timeIdeal_map_originalTarget :
    Ideal.map (Ideal.Quotient.mk (Local.equation c)) (originalD5TimeIdeal K) =
      originalD5TargetTimeIdeal c := by
  rw [originalD5TimeIdeal, originalD5TargetTimeIdeal, Ideal.map_span, Set.image_singleton]

private theorem equationIdeal_map_timeCentral :
    Ideal.map (Ideal.Quotient.mk (originalD5TimeIdeal K)) (Local.equation c) =
      originalD5CentralAmbientEquationIdeal K := by
  rw [Local.equation, originalD5CentralAmbientEquationIdeal, Ideal.map_span, Set.image_singleton,
    originalD5CentralEquation_reads_mod_t c]

def originalD5CentralTargetEquiv :
    (Local.BaseRing c ⧸ originalD5TargetTimeIdeal c) ≃+*
      (S K ⧸ originalD5TimeIdeal K) ⧸ originalD5CentralAmbientEquationIdeal K :=
  (Ideal.quotEquivOfEq (timeIdeal_map_originalTarget c).symm).trans
    ((DoubleQuot.quotQuotEquivComm (Local.equation c) (originalD5TimeIdeal K)).trans
      (Ideal.quotEquivOfEq (equationIdeal_map_timeCentral c)))

private theorem quotEquivOfEq_reads {R : Type u} [CommRing R] {I J : Ideal R}
    (h : I = J) (f : R) :
    Ideal.quotEquivOfEq h (Ideal.Quotient.mk I f) = Ideal.Quotient.mk J f := by
  cases h
  rfl

theorem originalD5CentralTargetEquiv_read (f : S K) :
    originalD5CentralTargetEquiv c
        (Ideal.Quotient.mk (originalD5TargetTimeIdeal c) (Ideal.Quotient.mk (Local.equation c) f)) =
      Ideal.Quotient.mk (originalD5CentralAmbientEquationIdeal K)
        (Ideal.Quotient.mk (originalD5TimeIdeal K) f) := by
  unfold originalD5CentralTargetEquiv
  simp only [RingEquiv.trans_apply, quotEquivOfEq_reads]
  change Ideal.quotEquivOfEq (equationIdeal_map_timeCentral c)
      (DoubleQuot.quotQuotEquivComm (Local.equation c) (originalD5TimeIdeal K)
        (DoubleQuot.quotQuotMk (Local.equation c) (originalD5TimeIdeal K) f)) = _
  calc
    _ = Ideal.quotEquivOfEq (equationIdeal_map_timeCentral c)
        (DoubleQuot.quotQuotMk (originalD5TimeIdeal K) (Local.equation c) f) :=
      congrArg (fun a => Ideal.quotEquivOfEq (equationIdeal_map_timeCentral c) a)
        (DoubleQuot.quotQuotEquivComm_quotQuotMk (Local.equation c) (originalD5TimeIdeal K) f)
    _ = _ := quotEquivOfEq_reads (equationIdeal_map_timeCentral c) _

#print axioms originalD5CentralTargetEquiv
#print axioms originalD5CentralTargetEquiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
