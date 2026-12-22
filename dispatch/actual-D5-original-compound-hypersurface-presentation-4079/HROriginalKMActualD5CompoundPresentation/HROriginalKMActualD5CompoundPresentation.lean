import HROriginalKMActualD5CentralEquation

/-! An exact compound hypersurface presentation: the original formal
equation is the standard three-variable D5 equation plus t times a
four-variable series. Over C this is the form in Wemyss's cDV survey,
Definition 1.1 (arXiv:2103.16990), with the usual ADE identification.
This lemma does not import that classification as a Lean theorem. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open GenericDoubleRoot Singular Weyl
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

theorem originalD5FormalEquation_compoundPresentation :
    ∃ g : S K, H_c c = canonicalD5CentralEquation (K := K) + MvPowerSeries.X V.t * g := by
  have hdiff : H_c c - canonicalD5CentralEquation (K := K) ∈ originalD5TimeIdeal K :=
    Ideal.Quotient.eq.mp (originalD5CentralEquation_reads_mod_t c)
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hdiff
  refine ⟨g, ?_⟩
  calc
    H_c c = (H_c c - canonicalD5CentralEquation (K := K)) +
        canonicalD5CentralEquation (K := K) := (sub_add_cancel _ _).symm
    _ = _ := by rw [hg, add_comm]

#print axioms originalD5FormalEquation_compoundPresentation
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
