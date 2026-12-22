import HigherReconstruction.DiagonalBRTVMatrixArrow
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

variable {f : A} {X Y Z : Probe A (AddMonoidAlgebra.single 1 f)}

namespace Factor
variable (Q : Factor A f)

/-- The actual module quotient of the odd→even matrix block. -/
abbrev cok := Q.size.part A 0 ⧸ LinearMap.range Q.d₁

theorem killed (x : Q.cok) : f • x = 0 := by
  obtain ⟨y,rfl⟩ := (LinearMap.range Q.d₁).mkQ_surjective x
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,Q.even y⟩

theorem cok_finite : Module.Finite A Q.cok := by
  letI := Q.finite 0
  exact Module.Finite.of_surjective (LinearMap.range Q.d₁).mkQ (Submodule.mkQ_surjective _)
end Factor

variable (X : Probe A (AddMonoidAlgebra.single 1 f))

def foldMatch : (fold X).underlying.Match X where
  even := selectIso X 0
  odd := selectIso X (-1)
  left x := by
    apply Subtype.ext
    exact action (odd X) x.val
  right x := by
    apply Subtype.ext
    exact (coord_period (-1) ((odd X).val x.val)).trans (action (odd X) x.val)

theorem realMatch (Q : Factor A f) : Nonempty (Q.underlying.Match Q.realize) := by
  have h : Nonempty ((fold Q.realize).underlying.Match Q.realize) := ⟨foldMatch Q.realize⟩
  rw [Q.left] at h
  exact h

def equivalentCok : Fold.cok X ≃ₗ[A] (fold X).cok :=
  Submodule.Quotient.equiv _ _ (foldMatch X).even (by
    erw [← LinearMap.range_comp]
    refine (congrArg LinearMap.range (show (foldMatch X).even.toLinearMap.comp (Fold.d₁ X) =
      (fold X).d₁.comp (foldMatch X).odd.toLinearMap from
      LinearMap.ext (foldMatch X).left)).trans ?_
    exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _))

#print axioms Factor.killed
#print axioms foldMatch
#print axioms realMatch
#print axioms equivalentCok
end Z2
end HigherReconstruction.PointRecovery.Morita
end
