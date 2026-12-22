import HigherReconstruction.DiagonalBRTVRegular
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
universe u v w a d
variable {k : Type u} [Field k] {I : Type v} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] {R : Type a} [CommRing R] [Algebra k R] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
namespace BRTV


/-- Present R as the *ordinary* fibre itself; no functor comparing two
unrelated categorical models is assumed. -/
structure Fibre (k : Type u) [Field k] (R : Type a) [CommRing R] [Algebra k R]
    {I : Type v} (F : P k I) where
  π : P k I →ₐ[k] R
  onto : Function.Surjective π
  kernel : RingHom.ker π = Ideal.span {F}

namespace Fibre

omit [Fintype I] [DecidableEq I] in
theorem eq_zero (s : Fibre k R F) (x : P k I) :
    s.π x = 0 ↔ x ∈ Ideal.span {F} := by
  rw [← s.kernel,RingHom.mem_ker]

def ofEquiv (e : R ≃ₐ[k] Hyp F) : Fibre k R F where
  π := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ideal.span {F}))
  onto := e.symm.surjective.comp (Ideal.Quotient.mkₐ_surjective k _)
  kernel := by
    ext x
    rw [RingHom.mem_ker,AlgHom.comp_apply,AlgEquiv.coe_algHom,Ideal.Quotient.mkₐ_eq_mk,
      ← map_zero e.symm,e.symm.injective.eq_iff,Ideal.Quotient.eq_zero_iff_mem]

omit [Fintype I] [DecidableEq I] in
theorem commute (e : R ≃ₐ[k] Hyp F) (x : P k I) :
    e ((ofEquiv e).π x) = Ideal.Quotient.mk (Ideal.span {F}) x :=
  e.apply_symm_apply _

variable (s : Fibre k R F)
omit [Fintype I] [DecidableEq I] in
theorem kill : s.π F = 0 :=
  (s.eq_zero _).mpr (Ideal.subset_span (Set.mem_singleton F))

include s in
omit [DecidableEq I] in
theorem noetherian : IsNoetherianRing R := by
  letI := FiniteQuotient.Recognition.Periodic.Series.finite_noetherian k I
  exact isNoetherianRing_of_surjective (P k I) R s.π.toRingHom s.onto

#print axioms ofEquiv
#print axioms commute
#print axioms noetherian
end Fibre

end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
