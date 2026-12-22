import HigherReconstruction.DiagonalBRTVLiteralFunctionalMatrix21
import HigherReconstruction.DiagonalBRTVLiteralMatrixSlot31

/-! Reflect a single signed boundary equation with the same original
literal differential matrices on both sides. The unknown homotopy is
projected entrywise and retains its original integral grade. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {I : Type w} {F : MvPowerSeries I k}

private abbrev functionalBoundaryTable21 (F : MvPowerSeries I k) :=
  (literal (algebraMap k (MvPowerSeries I k)) F).dg

theorem literalFunctionalBoundary_reflect21 (Q T : Label F) (n : ℤ)
    (z : ((functionalBoundaryTable21 F).hom Q T).X (n+1))
    (w : Q.down.size.entries T.down.size (MvPowerSeries I K) n)
    (hw : T.down.D.map (MvPowerSeries.map (algebraMap k K)) * w.val -
      twist n (w.val * Q.down.D.map (MvPowerSeries.map (algebraMap k K))) =
      (raw (algebraMap k (MvPowerSeries I k)) (q:=Q) (r:=T) (n:=n+1) z).map
        (MvPowerSeries.map (algebraMap k K))) :
    ∃ h : ((functionalBoundaryTable21 F).hom Q T).X n,
      ((functionalBoundaryTable21 F).hom Q T).d n h = z := by
  obtain ⟨ℓ,hℓ⟩ := ContactDescent.scalar_projection k K
  let x : Q.down.size.entries T.down.size (MvPowerSeries I k) n :=
    ⟨literalFunctionalMatrix21 ℓ w.val, fun a b hp => by
      rw [literalFunctionalMatrix_apply21, w.property a b hp, map_zero]⟩
  refine ⟨literalMatrixFromSlot31 (algebraMap k (MvPowerSeries I k)) Q T n x,?_⟩
  apply literalMatrixRaw_injective31 (algebraMap k (MvPowerSeries I k)) Q T (n+1)
  rw [entry_d,literalMatrixFromSlot_raw31]
  have h := congrArg (literalFunctionalMatrix21 (I:=I) ℓ) hw
  rw [map_sub,twist_map,literalFunctionalMatrix_mul_left21,literalFunctionalMatrix_mul_right21,
    literalFunctionalMatrix_map21 ℓ hℓ] at h
  exact h

#print axioms literalFunctionalBoundary_reflect21
end HigherReconstruction.PointRecovery.Morita.Z2
end
