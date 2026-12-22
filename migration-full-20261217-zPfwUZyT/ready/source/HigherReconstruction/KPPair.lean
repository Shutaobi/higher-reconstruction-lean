import HigherReconstruction.KPChart

/-! Same T, both ordinary full Koszul probes, actual live shifted copies.
No H⁰-only equivalence or unidentified image of a regular object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open PointRecovery PointRecovery.Morita HHPrimitive
open Axis.MatrixBar.FirstJet
universe u w w'
set_option maxRecDepth 5600
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000
variable {k : Type u} [Field k] {I I' : Type u}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
    [Algebra k R₀] [Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
    {S : Singularity k R₀} {S' : Singularity k R₁}
    {F : P k I} {b : I → P k I} {G : P k I'} {b' : I' → P k I'}
    {s : Fibre k R₀ F} {s' : Fibre k R₁ G}

namespace Singularity
/-- Includes both actual enhanced comparison zigzags in one category.
The end indexed by T on the primed route is literally the same one as
in the four-block and shift witnesses. -/
structure AtRegular (r : Route S'.supported S.supported)
    (b : I → P k I) (b' : I' → P k I') (T : S.supported.Obj) : Prop where
  image : Selected r S'.marked S.marked T
  rows : Nonempty (ShiftRows S.supported S.marked T)
  left : Nonempty (COS.Zigzag (Assemble.dg (HExt.model b false))
    (Assemble.dg (S.supported.dg.atLabel S.marked)))
  right : Nonempty (COS.Zigzag (Assemble.dg (HExt.model b' false))
    (Assemble.dg (S.supported.dg.atLabel T)))

namespace FullSource
variable (U : FullSource s S) (V : FullSource s' S')
  (nz : F ≠ 0) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
  (nz' : G ≠ 0) (h' : G ∈ IsLocalRing.maximalIdeal (P k I')^2) (hb' : Splits G b')
include U V nz h hb nz' h' hb'

theorem at_regular {r : Route S'.supported S.supported} {T : S.supported.Obj}
    (mark : r.carries S'.marked T) : AtRegular (S:=S) (S':=S') r b b' T := by
  have im := r.at_image S'.marked S.marked S'.generates S.generates
    (V.finite_mark nz' h' hb') (U.finite_mark nz h hb) mark
  exact ⟨im,im.shift_rows (U.eligible nz h).1.1 (V.alive nz' h' hb') (U.alive nz h hb),
    U.full_right nz h hb,⟨(V.full_right nz' h' hb').some.concat im.ends.some⟩⟩

theorem selected_full (p : OnPerfect S'.supported S.supported) :
    ∃ T, AtRegular (S:=S) (S':=S')
      (p.descend (V.eligible nz' h') (U.eligible nz h)) b b' T := by
  let r := p.descend (V.eligible nz' h') (U.eligible nz h)
  obtain ⟨T,hT⟩ := r.total.1 S'.marked
  exact ⟨T,U.at_regular V nz h hb nz' h' hb' hT⟩

#print axioms at_regular
#print axioms selected_full
end FullSource

namespace Comparison
variable [CharZero k] {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
    {A : Split k I J} {B : Split k I' J'}
    {e : R₀ ≃ₐ[k] Hyp A.potential} {e' : R₁ ≃ₐ[k] Hyp B.potential}
    (U : Comparison A e S) (V : Comparison B e' S')
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)

/-- This uses the exact original augmentation via Source.adjusted and
Source.augmentation; the coordinates still include every quadratic pair. -/
def to_full (U : Comparison A e S) : FullSource (Source.presentation A e) S :=
  ⟨U.orlov,U.coker,U.pv⟩

theorem selected_normalized (p : OnPerfect S'.supported S.supported) :
    ∃ T, AtRegular (S:=S) (S':=S') (p.descend (V.eligible nz') (U.eligible nz))
      A.normalized.cols B.normalized.cols T :=
  U.to_full.selected_full V.to_full (A.preserves_nonzero nz) A.normalized.chart.h
    A.normalized.chart.hb (B.preserves_nonzero nz') B.normalized.chart.h
    B.normalized.chart.hb p

#print axioms to_full
#print axioms selected_normalized
end Comparison
end Singularity
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
