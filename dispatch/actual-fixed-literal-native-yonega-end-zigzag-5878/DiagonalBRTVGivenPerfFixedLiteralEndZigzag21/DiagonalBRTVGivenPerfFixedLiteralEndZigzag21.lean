import HigherReconstruction.DiagonalBRTVMarkedRouteYonedaEndZigzag21
import HigherReconstruction.DiagonalBRTVGivenPerfFixedLiteralGenerator21

/-! The exact left printed Fold and the exact right literal label
transported from the selected image of that generator by the given
enhanced Perf equivalence. Both outer legs are the original same Coker
routes with their actual matching data. The right label need not be
the right printed Fold or the right residue. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita DiagonalDGA
open Fibre
universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualCanonicalGivenPerf_fixedLiteralEndZigzag21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (L : ConstructedProjectiveQuartetInputs31 (F:=A.normalized.potential)
      (Source.presentation A e))
    (M : ConstructedProjectiveQuartetInputs31 (F:=B.normalized.potential)
      (Source.presentation B e'))
    (p : OnPerfect (S₀).supported (T₀).supported)
    (Z : Z2.Label B.normalized.potential)
    (hZ :
      let Y := Classical.choose (actualCanonicalGivenPerf_finiteGenerator21 A B e e' nz nz' L M p)
      (actualConstructedProjectiveCokerSmallRoute31 (Source.presentation B e') M.Q
        (Source.regular_fibre B nz') M.drinfeld M.lifting M.allPerfect
        M.cw M.d M.cardEq M.cover M.onto).carries Z Y.val) :
    Zigzag ((ordinary A.normalized.potential).model.dg.atLabel
      (nativeAllKoszulPrintedPointLabel31 A.normalized.chart.hb))
      ((ordinary B.normalized.potential).model.dg.atLabel Z) := by
  let w := actualCanonicalGivenPerf_finiteGenerator21 A B e e' nz nz' L M p
  let Y := Classical.choose w
  have hY := Classical.choose_spec w
  let σ : Route (ordinary A.normalized.potential).model (S₀).model :=
    actualConstructedProjectiveCokerSmallRoute31 (Source.presentation A e) L.Q
      (Source.regular_fibre A nz) L.drinfeld L.lifting L.allPerfect
      L.cw L.d L.cardEq L.cover L.onto
  let τ : Route (ordinary B.normalized.potential).model (T₀).model :=
    actualConstructedProjectiveCokerSmallRoute31 (Source.presentation B e') M.Q
      (Source.regular_fibre B nz') M.drinfeld M.lifting M.allPerfect
      M.cw M.d M.cardEq M.cover M.onto
  have hκ : σ.carries (nativeAllKoszulPrintedPointLabel31 A.normalized.chart.hb) (S₀).residue :=
    actualConstructedProjectivePrinted_carries31
      (Source.presentation A e) L.Q (Source.regular_fibre A nz)
      L.drinfeld L.lifting L.allPerfect L.cw L.d L.cardEq L.cover L.onto
      A.normalized.chart.h A.normalized.chart.hb (A.preserves_nonzero nz)
  have hZY : τ.carries Z Y.val := hZ
  have mid : Zigzag ((S₀).supported.dg.atLabel (S₀).marked) ((T₀).supported.dg.atLabel Y) :=
    p.givenYonedaCarries_endZigzag21 hY.1
  exact (σ.givenCarries_endZigzag21 hκ).trans (mid.trans (τ.givenCarries_endZigzag21 hZY).symm)

#print axioms actualCanonicalGivenPerf_fixedLiteralEndZigzag21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
