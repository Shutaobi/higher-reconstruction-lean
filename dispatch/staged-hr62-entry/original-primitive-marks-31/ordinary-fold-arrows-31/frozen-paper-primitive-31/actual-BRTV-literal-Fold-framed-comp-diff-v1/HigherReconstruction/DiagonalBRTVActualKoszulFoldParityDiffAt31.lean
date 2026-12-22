import HigherReconstruction.DiagonalBRTVActualKoszulFoldParityDiff31

/-! The same curved commutator with arbitrary representatives of each
true parity. This isolates the two legal normalized values 0 and 1
without casting the entire Fold carrier by a degree expression. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}

theorem foldParityRangeHom_curvedAt31 {n : ℤ} {f : Homogeneous A.base B.base n}
    (hf : f ∈ actualKoszulCohsHom31 A B n) (p q s t : ℤ)
    (hF : q%2=(p+n)%2) (hDB : t%2=(q+1)%2) (hDA : s%2=(p+1)%2)
    (hG : t%2=(s+n)%2) (hEnd : t%2=(p+(n+1))%2) :
    foldParityRangeHom31 (delta n f) p t hEnd =
      (foldParityRangeD31 B q t hDB).comp (foldParityRangeHom31 f p q hF) -
      degreeSign (P k I) n •
        (foldParityRangeHom31 f s t hG).comp (foldParityRangeD31 A p s hDA) :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (foldTotalCohs_curved31 hf) x.val)

#print axioms foldParityRangeHom_curvedAt31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
