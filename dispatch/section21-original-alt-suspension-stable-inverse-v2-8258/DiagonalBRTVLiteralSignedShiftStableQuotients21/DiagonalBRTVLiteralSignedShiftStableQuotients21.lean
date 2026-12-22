import HigherReconstruction.DiagonalBRTVExactSliceQuotientDefects21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21
import HigherReconstruction.DiagonalBRTVLiteralShiftMiddleProjective21

/-! The same original signed quotient and the given other exact
quotient are mutually inverse modulo their actual finite
projective middles. The only geometric Frobenius input is the
single extension v₀ j' = j_Q across the other row. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSignedShift_quotientsInverseModuloMiddles21
    (aAff : Affine F) (J' S' : Coh R) [Module.Projective R J'.M]
    (other : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (v₀ : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (hv : ∀ x, v₀ (other.i x) = literalShiftInclR31 s Q.down x) :
    Module.Projective R (s.literalShiftFreeCoh31 Q.down).M ∧
    ∃ (u₀ : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] J'.M) (α : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R] S'.M) (β : S'.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
      (t : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M) (t' : S'.M →ₗ[R] J'.M),
      (∀ x, u₀ (literalShiftInclR31 s Q.down x) = other.i x) ∧
      (∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = other.p (u₀ z)) ∧
      (∀ z, β (other.p z) = literalSignedShiftQuotientR21 s Q.down (v₀ z)) ∧
      β.comp α - LinearMap.id = (literalSignedShiftQuotientR21 s Q.down).comp t ∧
      α.comp β - LinearMap.id = other.p.comp t' := by
  obtain ⟨u₀,α,hu,hα⟩ := literalSignedShift_compareQuotient21 s Q aAff other.i other.p other.zero
  let src := literalSignedShiftSlice21 s Q aAff
  obtain ⟨β,t,t',hβ,ht,ht'⟩ :=
    Slice.quotientReverseWithDefects21 src other u₀ v₀ α hu hv hα
  exact ⟨literalShiftFreeCoh_projective21 s Q.down,u₀,α,β,t,t',hu,hα,hβ,ht,ht'⟩

#print axioms literalSignedShift_quotientsInverseModuloMiddles21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
