import HigherReconstruction.DiagonalBRTVGivenPerfFixedLiteralGenerator21
import HigherReconstruction.DiagonalBRTVInternalHullFromAmbientSameTest21

/-! The fixed pre-twist image of the original left generator and the
right printed Fold both generate internally in the very same right
literal residue Hull. This only supplies density for the actual two
restrictions; no Hochschild comparison or new object match is asserted. -/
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

theorem actualCanonicalGivenPerf_fixedLiteralKellerGenerators21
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
    let C := (ordinary B.normalized.potential).model.dg
    let K₀ := nativeAllKoszulPrintedPointLabel31 B.normalized.chart.hb
    let H := C.full (fun X : Subtype (C.Hull K₀) => X.val)
    ∃ Z₀ : Subtype (C.Hull K₀), Z₀.val = Z ∧
      (∀ X : Subtype (C.Hull K₀), H.Hull Z₀ X) ∧
      (∀ X : Subtype (C.Hull K₀), H.Hull (⟨K₀,.base⟩ : Subtype (C.Hull K₀)) X) := by
  obtain ⟨Z₀,eZ,hK⟩ := actualCanonicalGivenPerf_fixedLiteralGenerator21 A B e e' nz nz' L M p Z hZ
  let C := (ordinary B.normalized.potential).model.dg
  let K₀ := nativeAllKoszulPrintedPointLabel31 B.normalized.chart.hb
  have hK₀ : C.Hull Z₀.val K₀ := by
    rw [eZ]
    exact hK
  refine ⟨Z₀,eZ, ?_, ?_⟩
  · exact fun X => Table.Hull.full_generator_of_reverseAmbient21 Z₀ hK₀ X
  · exact fun X => Table.Hull.generator K₀ X

#print axioms actualCanonicalGivenPerf_fixedLiteralKellerGenerators21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
