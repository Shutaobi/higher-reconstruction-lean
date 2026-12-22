import HigherReconstruction.DiagonalBRTVActualLiteralNativeTestFiniteHull21
import HigherReconstruction.DiagonalBRTVNativeAtClosedPointMarkedTransfer21
import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetInputs31
import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetPrintedMark31

/-! The exact closed-point criterion for the whole canonical SY
enhancement, transported from the literal MF table through the
physical original τ and printed κ mark. Its only further geometric
input is the specialized Takahashi order on the same native Coker. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open SYStalk.OmegaCup31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F)
private abbrev printedLiteralFiniteTable21 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => printedLiteralFiniteTable21 F

theorem actualCanonicalAtClosedPointOfNativeTest21
    (p : ConstructedProjectiveQuartetInputs31 s) (a : Affine F) (hF : F ≠ 0)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
    (t : (s.actualLiteralEntryCokerRep31).Takahashi (actualNativeTestPeriodicCat31 (ℒ))) :
    Hyperbolic.AtClosedPoint (actualSYReferenceSingularity31 k (R:=R)) := by
  let r := actualConstructedProjectiveCokerSmallRoute31
    s p.Q a p.drinfeld p.lifting p.allPerfect p.cw p.d p.cardEq p.cover p.onto
  have hr := actualConstructedProjectivePrinted_carries31
    s p.Q a p.drinfeld p.lifting p.allPerfect p.cw p.d p.cardEq p.cover p.onto h hb hF
  have hEq := actualConstructedProjectiveCokerIsEquivalence31
    s p.Q a p.drinfeld p.lifting p.allPerfect p.cw p.d p.cardEq p.cover p.onto
  exact Hyperbolic.nativeAtClosedPoint_of_markedRoute21 (actualSYReferenceSingularity31 k (R:=R))
    r (nativeAllKoszulPrintedPointLabel31 hb) hr
    (actualLiteralNativeTestFiniteHull21 k s a h hb t hEq hF)

#print axioms actualCanonicalAtClosedPointOfNativeTest21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
