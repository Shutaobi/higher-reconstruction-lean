import HigherReconstruction.DiagonalBRTVOriginalLiteralStableKernel31

/-! Two actual closed literal matrices yield the same H⁰ class precisely
when the difference of their original cokernel arrows factors through
a finite projective R-module. No arbitrary target comparison enters. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (cls cls_eq)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

private abbrev stableClassesTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => stableClassesTable31 F

theorem originalLiteralStableCoker_class_iff31 (x y : (ℒ).ZMap Q T 0)
    (hnz : Function.Injective (fun p : P k I => F*p)) :
    Table.degreeZero x = Table.degreeZero y ↔
      ∃ M : Coh R, Module.Projective R M.M ∧
        ∃ (a : (s.entryCok Q.down).M →ₗ[R] M.M) (b : M.M →ₗ[R] (s.entryCok T.down).M),
          s.onLiteralClosedCoker31 x - s.onLiteralClosedCoker31 y = b.comp a := by
  let D := (ℒ).hom Q T
  let z : D.X ((-1:ℤ)+1) := x.val-y.val
  have hd :
      Table.degreeZero x = Table.degreeZero y ↔
        ∃ w : D.X (-1), D.d (-1) w = (x-y).val := by
    change (cls D 0 x = cls D 0 y) ↔ ∃ w : D.X (-1), D.d (-1) w = z
    exact (cls_eq x y).trans (DiagonalEnriched.boundary_at (D:=D) (n:=(-1:ℤ)) z)
  exact hd.trans (by rw [← s.onLiteralClosedCoker_sub31]; exact originalLiteralCoker_stableKernel31 s (x-y) hnz)

#print axioms originalLiteralStableCoker_class_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
