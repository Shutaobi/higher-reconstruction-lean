import HigherReconstruction.DiagonalBRTVQuotient
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The quotient of the original ambient ring by its literal equation
has its canonical k-linear ring identification with the actual fibre
target. Its map is the factor of the recorded π, not a new chart. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
universe u v w
variable {k : Type u} {I : Type v} [Field k] {R : Type w} [CommRing R] [Algebra k R]
variable {F : P k I}

def actualFibreCanonicalQuotientEquiv31 (s : Fibre k R F) :
    (P k I ⧸ Ideal.span ({F} : Set (P k I))) ≃ₐ[k] R := by
  let L : (P k I ⧸ Ideal.span ({F} : Set (P k I))) →ₐ[k] R :=
    Ideal.Quotient.liftₐ (Ideal.span ({F} : Set (P k I))) s.π
      (fun x hx => (s.eq_zero x).mpr hx)
  refine AlgEquiv.ofBijective L ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero L).mpr
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((s.eq_zero x).mp hz)
  · intro y
    obtain ⟨x, rfl⟩ := s.onto y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩

theorem actualFibreCanonicalQuotientEquiv_mk31 (s : Fibre k R F) (x : P k I) :
    actualFibreCanonicalQuotientEquiv31 s (Ideal.Quotient.mk (Ideal.span {F}) x) =
      s.π x := rfl

#print axioms actualFibreCanonicalQuotientEquiv31
#print axioms actualFibreCanonicalQuotientEquiv_mk31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
