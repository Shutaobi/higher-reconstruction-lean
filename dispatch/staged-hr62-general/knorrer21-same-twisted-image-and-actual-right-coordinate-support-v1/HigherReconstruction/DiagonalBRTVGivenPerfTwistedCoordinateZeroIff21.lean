import HigherReconstruction.DiagonalBRTVLiteralPrintedCoordinateHullCenter21
import HigherReconstruction.DiagonalBRTVGivenPerfTwistedLiteralHullImage21
import HigherReconstruction.DiagonalEnhancementPull

/-! An actual W, the same supplied Perf comparison, and the same
right literal Hull. Vanishing at its printed point and simultaneous
transport of vanishing at the actual twisted image are two separate
conclusions. No value at that image is assumed or inferred. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Route
universe u v w t
variable {k : Type u} [Field k] {C D : Category.{u,v,w} k}

theorem center_family_zero_iff_of_carries21 (r : Route C D)
    {X : C.Obj} {Y : D.Obj} (h : r.carries X Y)
    {I : Type t} (s : I → D.dg.Center) :
    (∀ i, (r.center (s i)).val X = 0) ↔ (∀ i, (s i).val Y = 0) :=
  ⟨fun e i => (r.center_zero (s i) h).mp (e i),fun e i => (r.center_zero (s i) h).mpr (e i)⟩

#print axioms center_family_zero_iff_of_carries21
end HigherReconstruction.PointRecovery.Morita.Route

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

theorem actualCanonicalGivenPerf_twistedCoordinateZero_iff21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (L : ConstructedProjectiveQuartetInputs31 (F:=A.normalized.potential)
      (Source.presentation A e))
    (M : ConstructedProjectiveQuartetInputs31 (F:=B.normalized.potential)
      (Source.presentation B e'))
    (p : OnPerfect (S₀).supported (T₀).supported) (W : Potential k A.normalized.T)
    (N : Hoch.Model (literalTargetCoordinateTable21 B.normalized.potential)) :
    let H := literalPrintedCoordinateHull21 B.normalized.chart.hb
    let c := literalPrintedCoordinateHullCenter21 N B.normalized.chart.hb
    let T' := literalPrintedCoordinateHullPoint21 B.normalized.chart.hb
    let XW := Singularity.originalChartTwistLabel21 (A:=A) W
    ∃ (r : Route A.normalized.chart.geometry H) (Z : H.Obj),
      r.carries XW Z ∧
      (∀ i : J, (c i).val T' = 0) ∧
      ((∀ i : J, (r.center (c i)).val XW = 0) ↔ (∀ i : J, (c i).val Z = 0)) := by
  obtain ⟨qL,qR,X,Y,Z,_,hW,hPerf,_,hZ⟩ :=
    actualCanonicalGivenPerf_twistedLiteralHullImage21 A B e e' nz nz' L M p W
  let U := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz L
  let V := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 B e' nz' M
  let r₁ := p.descend (U.eligible nz) (V.eligible nz')
  have hm : r₁.carries X Y := p.carries (U.eligible nz) (V.eligible nz') hPerf
  let r := qL.trans (r₁.trans qR.symm)
  have hr : r.carries (Singularity.originalChartTwistLabel21 (A:=A) W) Z := ⟨X,hW,Y,hm,hZ⟩
  exact ⟨r,Z,hr,fun i => literalPrintedCoordinateHullCenter_atPoint_zero21 N B.normalized.chart.hb i,
    r.center_family_zero_iff_of_carries21 hr (literalPrintedCoordinateHullCenter21 N B.normalized.chart.hb)⟩

#print axioms actualCanonicalGivenPerf_twistedCoordinateZero_iff21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
