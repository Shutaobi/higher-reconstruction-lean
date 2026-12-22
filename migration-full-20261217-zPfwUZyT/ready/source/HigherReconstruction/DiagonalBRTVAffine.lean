import HigherReconstruction.DiagonalBRTVRegular
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FiniteType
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


open scoped TensorProduct

/-- Conditions of BRTV Context 2.1, Def. 2.2, Th. 2.49(2), in the
specific case X = S = Spec(k[[X]]). Here the relative base *is the
power series ring*, not the coefficient field. Flatness is flatness of
the structural morphism, not flatness over the affine line. -/
structure Affine (F : P k I) : Prop where
  localRing : IsLocalRing (P k I)
  regular : Parameters k I
  finite : Algebra.FiniteType (P k I) (P k I)
  flat : Module.Flat (P k I) (P k I)
  separated : Function.Surjective (Algebra.TensorProduct.lmul' (P k I) (S:=P k I))
  resolution : ∀ (M : Type (max u v)) [AddCommGroup M] [Module (P k I) M]
    [Module.Finite (P k I) M], ∃ n, ∃ f : (Fin n → P k I) →ₗ[P k I] M, Function.Surjective f
  nonzerodivisor : Function.Injective (fun x => F*x)

theorem affine (nz : F ≠ 0) : Affine F := by
  refine ⟨inferInstance,parameters k I,inferInstance,inferInstance,?_,?_,?_⟩
  · intro x
    refine ⟨x ⊗ₜ[P k I] 1,?_⟩
    exact mul_one x
  · intro M _ _ _
    obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R:=P k I) (M:=M)
    refine ⟨n,Fintype.linearCombination (P k I) s,LinearMap.range_eq_top.mp ?_⟩
    rw [Fintype.range_linearCombination,hs]
  · intro a b h
    have t : F * (a-b) = 0 := by rw [mul_sub,sub_eq_zero];exact h
    exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left nz)

#print axioms affine

end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
