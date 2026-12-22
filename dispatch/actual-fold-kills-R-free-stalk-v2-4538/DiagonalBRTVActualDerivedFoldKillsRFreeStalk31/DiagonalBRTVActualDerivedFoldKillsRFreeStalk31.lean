import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFoldOnKStrict31
import HigherReconstruction.DiagonalBRTVActualKoszulKFreeFoldLiteral31
import HigherReconstruction.DiagonalBRTVActualKoszulCellToRFreeDerivedIso31
import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroTransport31
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Algebra.Ring.Basic

/-! The genuine Fold on the exact first native K quotient kills the
restriction of every original R-free shifted stalk. This combines
the actual K-free contraction, the real Cartier unit and the proved
strict-to-derived Fold comparison, on their identical models. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 CategoryTheory PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev nativeRFreeFoldLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "L" => nativeRFreeFoldLiteralTable31 F

private def nativeRFreeCellFoldLabel31 (a : Affine F) (q : ℤ) (r : ℕ) :
    Table.OriginalHZeroObj31 (L) :=
  (actualKoszulCohsDerivedFoldOnK31 a).obj ((q31 F).obj (nativeKoszulObj31 s (nativeRFreeCell31 R q r)))

private def nativeCellPlainProjective31 (q : ℤ) (r : ℕ) : actualKoszulFiniteProjectiveObj31 F :=
  literalKFreeFoldProjective31 F (nativeKoszulPlainCell31 q r) (fun i => by
    change Module.Projective (P k I) (Fin (nativeKoszulCellRank31 q r i) → P k I)
    infer_instance)

private def nativeRFreeCellFoldIso31 (a : Affine F) (q : ℤ) (r : ℕ) :
    (⟨actualCohsFoldLabel31 (nativeCellPlainProjective31 (F:=F) q r)⟩ :
      Table.OriginalHZeroObj31 (L)) ≅ nativeRFreeCellFoldLabel31 s a q r := by
  letI : IsDomain (P k I) := NoZeroDivisors.to_isDomain (P k I)
  have hF : F ≠ 0 := by
    intro h
    have hz : F * (0 : P k I) = F * 1 := by simp only [h,zero_mul]
    exact zero_ne_one (a.nonzerodivisor hz)
  let B := nativeCellPlainProjective31 (F:=F) q r
  let H := actualKoszulCohsDerivedFoldOnK31 a
  have j : H.obj ((q31 F).obj (nativeKoszulCell31 (F:=F) q r)) ≅
      (⟨actualCohsFoldLabel31 B⟩ : Table.OriginalHZeroObj31 (L)) :=
    (actualKoszulCohsDerivedFoldOnK_strict31 a).app B
  exact j.symm ≪≫ H.mapIso (nativeKoszulCellToRFreeDerivedIso31 s hF q r)

theorem nativeRFreeCell_actualDerivedFold_identZero31 (a : Affine F) (q : ℤ) (r : ℕ) :
    (L).ident (nativeRFreeCellFoldLabel31 s a q r).val = 0 := by
  let C := nativeKoszulPlainCell31 (k:=k) (I:=I) q r
  have hp : NativeBoundedProjective31 C := by
    intro i
    change Module.Projective (P k I) (Fin (nativeKoszulCellRank31 q r i) → P k I)
    infer_instance
  exact Table.originalHZero_literal_identZero_iso31 (L) (nativeRFreeCellFoldIso31 s a q r)
    (literalKFreeFoldOriginal_identZero31 C hp)

#print axioms nativeRFreeCell_actualDerivedFold_identZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
