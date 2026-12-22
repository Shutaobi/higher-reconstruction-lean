import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceSliceCut31

/-! The two rows at the original uncut-to-capped comparison: the same
Coker projection lands in the cap, and kills the next original row.
This is not a map in the bounded localization of the uncut cochain. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool)

def actualLiteralFreeSourceCapIndexProjection31 (n : ℕ) :
    ((actualLiteralFreeSourceRows31 s Q a initial).term n.succ).M →ₗ[R]
      (actualLiteralFreeSourceCap31 s Q a initial n).extra.M :=
  actualLiteralFreeSliceProj31 s Q initial n.succ

theorem actualLiteralFreeSourceCapIndexProjection_into31 (n : ℕ)
    (x : ((actualLiteralFreeSourceRows31 s Q a initial).term n.succ).M) :
    (actualLiteralFreeSourceCap31 s Q a initial n).into
        (actualLiteralFreeSourceCapIndexProjection31 s Q a initial n x) =
      (actualLiteralFreeSourceRows31 s Q a initial).d n x := rfl

theorem actualLiteralFreeSourceCapIndexProjection_next31 (n : ℕ)
    (x : ((actualLiteralFreeSourceRows31 s Q a initial).term n.succ.succ).M) :
    actualLiteralFreeSourceCapIndexProjection31 s Q a initial n
      ((actualLiteralFreeSourceRows31 s Q a initial).d n.succ x) = 0 := by
  change actualLiteralFreeSliceProj31 s Q initial n.succ
    (actualLiteralFreeSliceDiff31 s Q initial n.succ x) = 0
  exact (actualLiteralFreeSliceCap_exact31 s Q initial n.succ _).mpr
    ⟨actualLiteralFreeSliceProj31 s Q initial n.succ.succ x, rfl⟩

#print axioms actualLiteralFreeSourceCapIndexProjection31
#print axioms actualLiteralFreeSourceCapIndexProjection_into31
#print axioms actualLiteralFreeSourceCapIndexProjection_next31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
