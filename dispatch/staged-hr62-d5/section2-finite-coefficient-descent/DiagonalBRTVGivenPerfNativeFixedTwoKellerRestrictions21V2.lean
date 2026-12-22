import HigherReconstruction.DiagonalBRTVGivenPerfFixedLiteralKellerGenerators21
import HigherReconstruction.DiagonalWalkLiteralKellerMarkedTensor31

/-! Direct §2.1 Keller applicability before twisting. The one common
ambient table is the literal right printed-factorization Hull. The
left label represents the original given Perf image via the same
Coker route; the right label is the original printed residue object.
The named split-generation theorem is applied to the two actual full
restriction maps, not to an arbitrary isomorphism of HH groups. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Fibre Table.Walk
universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

def nativeKellerLiteralPointIn21 {C : Category.{u,v,w} k} (X : C.Obj) :
    (Table.single (C.dg.atLabel X)).Embedding C.dg where
  obj := fun _ => X
  arrow := Table.identity _

omit [CharZero k] in
theorem nativeKellerLiteralPointIn_total21 {C : Category.{u,v,w} k} (X : C.Obj) :
    Total (nativeKellerLiteralPointIn21 X) := by
  intro _ _ _
  exact Function.bijective_id

theorem actualCanonicalGivenPerf_nativeFixedTwoKellerRestrictions21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (L : ConstructedProjectiveQuartetInputs31 (F:=A.normalized.potential)
      (Source.presentation A e))
    (M : ConstructedProjectiveQuartetInputs31 (F:=B.normalized.potential)
      (Source.presentation B e'))
    (p : OnPerfect (S₀).supported (T₀).supported)
    (named : Hoch.LiteralKellerOrdinarySplitGeneration31.{u,u} k) :
    let Y := Classical.choose (actualCanonicalGivenPerf_finiteGenerator21 A B e e' nz nz' L M p)
    let τ := actualConstructedProjectiveCokerSmallRoute31 (Source.presentation B e') M.Q
      (Source.regular_fibre B nz') M.drinfeld M.lifting M.allPerfect
      M.cw M.d M.cardEq M.cover M.onto
    let C := (ordinary B.normalized.potential).model
    let point := nativeAllKoszulPrintedPointLabel31 B.normalized.chart.hb
    let H := C.hull point
    let K₁ : H.Obj := ⟨point,Table.Hull.base⟩
    ∃ X : H.Obj, τ.carries X.val Y.val ∧
      (∀ r : ℤ, Function.Bijective (_root_.HigherReconstruction.PointRecovery.Morita.Table.Walk.actualWalkPullH31
        (nativeKellerLiteralPointIn_total21 (C:=H) X) r)) ∧
      (∀ r : ℤ, Function.Bijective (_root_.HigherReconstruction.PointRecovery.Morita.Table.Walk.actualWalkPullH31
        (nativeKellerLiteralPointIn_total21 (C:=H) K₁) r)) := by
  intro Y τ C point H K₁
  obtain ⟨Z,hZ⟩ := τ.total.2 Y.val
  obtain ⟨X,hX,hL,hR⟩ :=
    actualCanonicalGivenPerf_fixedLiteralKellerGenerators21 A B e e' nz nz' L M p Z hZ
  refine ⟨X, ?_, ?_, ?_⟩
  · rw [hX]
    exact hZ
  · intro r
    exact named.toActual (nativeKellerLiteralPointIn21 (C:=H) X)
      (nativeKellerLiteralPointIn_total21 (C:=H) X) hL r
  · intro r
    exact named.toActual (nativeKellerLiteralPointIn21 (C:=H) K₁)
      (nativeKellerLiteralPointIn_total21 (C:=H) K₁) hR r

#print axioms nativeKellerLiteralPointIn21
#print axioms nativeKellerLiteralPointIn_total21
#print axioms actualCanonicalGivenPerf_nativeFixedTwoKellerRestrictions21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
