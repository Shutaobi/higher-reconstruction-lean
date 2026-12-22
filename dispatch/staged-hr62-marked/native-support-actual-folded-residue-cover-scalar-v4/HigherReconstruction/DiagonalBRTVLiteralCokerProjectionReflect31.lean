import HigherReconstruction.DiagonalBRTVLiteralCokerCoverClassZero31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerLinear31

/-! The actual original canonical Σ reflects on its exact raw H⁰
endomorphisms. Faithfulness uses only the supplied equivalence of
this very functor and equality of the explicit fromMap values. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery PointRecovery.Morita FormalDiagonalHessian
open DiagonalClasses (cls)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 170000
private abbrev coverReadLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => coverReadLiteralTable31 k F
local notation "V" => actualSYReferenceSingularity31 k (R:=R)

theorem actualLiteralCokerProjection_inj31 {Q : Z2.Label F}
    (a : Affine F) (hEq : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence) :
    Function.Injective (actualSYReferenceLiteralCokerHom31 k s (Q:=Q) (T:=Q)) := by
  let E := actualSYLiteralCokerEquiv31 k s a hEq
  let Y : Table.OriginalHZeroObj31 (ℒ) := ⟨Q⟩
  intro x y hxy
  have hxy' : E.functor.map (X:=Y) (Y:=Y) x = E.functor.map (X:=Y) (Y:=Y) y := hxy
  exact E.functor.map_injective hxy'

theorem actualLiteralCokerProjection_zero31 {Q : Z2.Label F} (a : Affine F) :
    actualSYReferenceLiteralCokerHom31 k s (0 : (ℒ).Hom Q Q 0) = 0 := by
  let z : (ℒ).ZMap Q Q 0 := 0
  have hz : Table.degreeZero z = 0 := map_zero (cls ((ℒ).hom Q Q) 0)
  have hh : s.onLiteralClosedCoker31 z = 0 := actualLiteralClosedCoker_zero31 k s (Q:=Q)
  let q := (V).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok Q.down)
  calc
    _ = actualSYReferenceLiteralCokerHom31 k s (Table.degreeZero z) :=
      congrArg (actualSYReferenceLiteralCokerHom31 k s (Q:=Q) (T:=Q)) hz.symm
    _ = q (s.onLiteralClosedCoker31 z) := actualSYReferenceLiteralCokerHom_cls31 k s a z
    _ = 0 := (congrArg q hh).trans (map_zero q)

#print axioms actualLiteralCokerProjection_inj31
#print axioms actualLiteralCokerProjection_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
