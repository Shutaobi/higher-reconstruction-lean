import HigherReconstruction.DiagonalBRTVActualKoszulCellReductionRFreeIso31
import HigherReconstruction.DiagonalBRTVActualKoszulFreeReductionUnitIso31

/-! The actual K-free cell and the restriction of the original shifted
finite free R stalk are related by a specified iso in the existing
first K quotient. Both quasi and original-coordinate legs are visible. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

def nativeKoszulCellToRFreeDerivedIso31 [IsDomain (P k I)] (hF : F ≠ 0) (q : ℤ) (r : ℕ) :
    (q31 F).obj (nativeKoszulCell31 (F:=F) q r) ≅
      (q31 F).obj (nativeKoszulObj31 s (nativeRFreeCell31 R q r)) :=
  nativeKoszulCellReductionUnitIso31 s hF q r ≪≫
    ((nativeKoszulFunctor31 s) ⋙ q31 F).mapIso (nativeKoszulCellReductionRFreeIso31 s q r)

#print axioms nativeKoszulCellToRFreeDerivedIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
