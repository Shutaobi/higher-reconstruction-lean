import HigherReconstruction.DiagonalBRTVNativeFibreCanonicalQuotientEquiv31

/-! Read the whole quotient factor in the chart's original variance.
For an existing chart e, the construction recovers literally e.symm. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
universe u v w
variable {k : Type u} {I : Type v} [Field k] {R : Type w} [CommRing R] [Algebra k R]
variable {F : P k I}

theorem actualFibreCanonicalQuotientEquiv_comp_mk31 (s : Fibre k R F) :
    (actualFibreCanonicalQuotientEquiv31 s).toAlgHom.comp
      (Ideal.Quotient.mkₐ k (Ideal.span ({F} : Set (P k I)))) = s.π := by
  apply AlgHom.ext
  intro x
  exact actualFibreCanonicalQuotientEquiv_mk31 s x

theorem actualFibreCanonicalQuotientEquiv_ofEquiv31
    (e : R ≃ₐ[k] (P k I ⧸ Ideal.span ({F} : Set (P k I)))) :
    actualFibreCanonicalQuotientEquiv31 (Fibre.ofEquiv e) = e.symm := by
  apply AlgEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact actualFibreCanonicalQuotientEquiv_mk31 (Fibre.ofEquiv e) x

#print axioms actualFibreCanonicalQuotientEquiv_comp_mk31
#print axioms actualFibreCanonicalQuotientEquiv_ofEquiv31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
