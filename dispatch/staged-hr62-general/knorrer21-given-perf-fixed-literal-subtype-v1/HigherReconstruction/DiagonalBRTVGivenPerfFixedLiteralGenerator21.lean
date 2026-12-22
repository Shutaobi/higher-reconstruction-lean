import HigherReconstruction.DiagonalBRTVGivenPerfFiniteGeneratorWitness21
import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetPrintedMark31

/-! At the fixed literal target label, read the two actual finite
Hull witnesses for the generator selected by the given Perf
comparison. The transport is through the original constructed
projective Coker route and its checked printed residue mark. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Fibre
universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualCanonicalGivenPerf_fixedLiteralGenerator21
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
    ∃ Z₀ : Subtype ((ordinary B.normalized.potential).model.dg.Hull
      (nativeAllKoszulPrintedPointLabel31 B.normalized.chart.hb)),
      Z₀.val = Z ∧ (ordinary B.normalized.potential).model.dg.Hull Z
        (nativeAllKoszulPrintedPointLabel31 B.normalized.chart.hb) := by
  let w := actualCanonicalGivenPerf_finiteGenerator21 A B e e' nz nz' L M p
  let Y := Classical.choose w
  have hY := Classical.choose_spec w
  let τ : Route (ordinary B.normalized.potential).model (T₀).model :=
    actualConstructedProjectiveCokerSmallRoute31 (Source.presentation B e') M.Q
      (Source.regular_fibre B nz') M.drinfeld M.lifting M.allPerfect
      M.cw M.d M.cardEq M.cover M.onto
  have hZY : τ.carries Z Y.val := hZ
  have hκ : τ.carries (nativeAllKoszulPrintedPointLabel31 B.normalized.chart.hb) (T₀).residue :=
    actualConstructedProjectivePrinted_carries31
      (Source.presentation B e') M.Q (Source.regular_fibre B nz')
      M.drinfeld M.lifting M.allPerfect M.cw M.d M.cardEq M.cover M.onto
      B.normalized.chart.h B.normalized.chart.hb (B.preserves_nonzero nz')
  exact ⟨⟨Z,(τ.hull_iff hκ hZY).mpr hY.2.1⟩,
    rfl,(τ.hull_iff hZY hκ).mpr hY.2.2⟩

#print axioms actualCanonicalGivenPerf_fixedLiteralGenerator21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
