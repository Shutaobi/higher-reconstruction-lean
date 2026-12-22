import HigherReconstruction.DiagonalBRTVGivenPerfTwistedChartImage21
import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetPrintedMark31

/-! Read the same given-Perf image of the actual left W in the
original right literal Hull. One right supported Coker route carries
both the genuine right residue and the selected twisted image. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Axis.MatrixBar.FirstJet Fibre
universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualCanonicalGivenPerf_twistedLiteralHullImage21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (L : ConstructedProjectiveQuartetInputs31 (F:=A.normalized.potential)
      (Source.presentation A e))
    (M : ConstructedProjectiveQuartetInputs31 (F:=B.normalized.potential)
      (Source.presentation B e'))
    (p : OnPerfect (S₀).supported (T₀).supported) (W : Potential k A.normalized.T) :
    let C := (ordinary B.normalized.potential).model
    let K₁ := nativeAllKoszulPrintedPointLabel31 B.normalized.chart.hb
    let H := C.hull K₁
    ∃ (qL : Route A.normalized.chart.geometry (S₀).supported) (qR : Route H (T₀).supported)
      (X : (S₀).supported.Obj) (Y : (T₀).supported.Obj) (Z : H.Obj),
      qL.carries A.normalized.chart.Kpoint (Singularity.supportedResidueLabel31 (S₀)) ∧
      qL.carries (Singularity.originalChartTwistLabel21 (A:=A) W) X ∧
      p.equiv.carries (p.left.yoneda.obj X) (p.right.yoneda.obj Y) ∧
      qR.carries ⟨K₁,Table.Hull.base⟩ (Singularity.supportedResidueLabel31 (T₀)) ∧
      qR.carries Z Y := by
  obtain ⟨qL,X,Y,h₀,hW,hp⟩ := actualCanonicalGivenPerf_twistedChartImage21 A B e e' nz nz' L M p W
  let C := (ordinary B.normalized.potential).model
  let K₁ := nativeAllKoszulPrintedPointLabel31 B.normalized.chart.hb
  let τ : Route C (T₀).model :=
    actualConstructedProjectiveCokerSmallRoute31 (Source.presentation B e') M.Q
      (Source.regular_fibre B nz') M.drinfeld M.lifting M.allPerfect
      M.cw M.d M.cardEq M.cover M.onto
  have hκ : τ.carries K₁ (T₀).residue :=
    actualConstructedProjectivePrinted_carries31
      (Source.presentation B e') M.Q (Source.regular_fibre B nz')
      M.drinfeld M.lifting M.allPerfect M.cw M.d M.cardEq M.cover M.onto
      B.normalized.chart.h B.normalized.chart.hb (B.preserves_nonzero nz')
  obtain ⟨Z,hZ⟩ := τ.total.2 Y.val
  let Z₀ : (C.hull K₁).Obj := ⟨Z,(τ.hull_iff hκ hZ).mpr Y.property⟩
  obtain ⟨qR,hR⟩ := Slice.restrict_carries_allPairs21 τ (C.dg.Hull K₁)
    ((T₀).model.dg.Hull (T₀).residue) (fun _ _ h => τ.hull_iff hκ h)
  exact ⟨qL,qR,X,Y,Z₀,h₀,hW,hp,
    hR ⟨K₁,Table.Hull.base⟩ (Singularity.supportedResidueLabel31 (T₀)) hκ,hR Z₀ Y hZ⟩

#print axioms actualCanonicalGivenPerf_twistedLiteralHullImage21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
