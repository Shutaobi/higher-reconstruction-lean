import HigherReconstruction.DiagonalBRTVActualKoszulFiniteResolved31
import HigherReconstruction.DiagonalBRTVActualKoszulFiniteCell31

/-! The actual K-free object's Cartier reduction is the original
canonical reduction, not a selected substitute quasi. The unit on
that object becomes an isomorphism in the existing first quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

theorem literalKFreeReductionUnit_quasi31 (C : BoundedCoh (P k I))
    (hF : ∀ i (x : C.cochain.X i), F • x = 0 → x = 0) :
    quasi31 F (nativeKoszulReductionUnit31 s (literalKFreeCone31 F C)) :=
  nativeKoszulReductionUnit_quasi_of_cover31 s (literalKFreeCone31 F C) (nativeKoszulReductionFreeCover31 F C hF)

def literalKFreeReductionUnitIso31 (C : BoundedCoh (P k I))
    (hF : ∀ i (x : C.cochain.X i), F • x = 0 → x = 0) :
    (q31 F).obj (literalKFreeCone31 F C) ≅
      (q31 F).obj (nativeKoszulObj31 s (nativeKoszulReductionBoundedR31 s (literalKFreeCone31 F C))) := by
  let el := nativeKoszulReductionUnit31 s (literalKFreeCone31 F C)
  letI : IsIso ((q31 F).map el) := q31_inverts el (literalKFreeReductionUnit_quasi31 s C hF)
  exact asIso ((q31 F).map el)

theorem nativeKoszulCellReductionUnit_quasi31 [IsDomain (P k I)] (hF : F ≠ 0) (q : ℤ) (r : ℕ) :
    quasi31 F (nativeKoszulReductionUnit31 s (nativeKoszulCell31 (F:=F) q r)) :=
  nativeKoszulReductionUnit_quasi_of_cover31 s (nativeKoszulCell31 (F:=F) q r)
    (nativeKoszulCell_reductionCover31 hF q r)

def nativeKoszulCellReductionUnitIso31 [IsDomain (P k I)] (hF : F ≠ 0) (q : ℤ) (r : ℕ) :
    (q31 F).obj (nativeKoszulCell31 (F:=F) q r) ≅
      (q31 F).obj (nativeKoszulObj31 s (nativeKoszulReductionBoundedR31 s (nativeKoszulCell31 (F:=F) q r))) := by
  let el := nativeKoszulReductionUnit31 s (nativeKoszulCell31 (F:=F) q r)
  letI : IsIso ((q31 F).map el) := q31_inverts el (nativeKoszulCellReductionUnit_quasi31 s hF q r)
  exact asIso ((q31 F).map el)

#print axioms literalKFreeReductionUnitIso31
#print axioms nativeKoszulCellReductionUnitIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
