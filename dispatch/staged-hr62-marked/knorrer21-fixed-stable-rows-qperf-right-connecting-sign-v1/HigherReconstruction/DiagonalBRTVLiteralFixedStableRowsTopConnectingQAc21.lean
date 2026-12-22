import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsRightProjection21
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31

/-! The exact top quotient produces its own connecting roof already in
qAc. Both legs are on the one original j' and its actual signed A[1].
This is a named native roof, not a geometric Dist assertion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

abbrev literalFixedStableRowsTopSourceProjection21 :
    ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i ⟶
      nativeShift31 (object (s.entryCok Q.down)) 1 :=
  actualNativeChainConeSourceProjection31
    (show object (s.entryCok Q.down) ⟶ object J' from
      SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i)

def literalFixedStableRowsTopConnectingQAc21 :
    {d : (qAc R).obj (object S') ⟶
        (qAc R).obj (nativeShift31 (object (s.entryCok Q.down)) 1) //
      (qAc R).map (literalFixedStableRowsTopStalkProjection21 s J' S' top) ≫ d =
        (qAc R).map (literalFixedStableRowsTopSourceProjection21 s J' S' top)} := by
  let J : BoundedCoh R := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i
  let A₁ : BoundedCoh R := nativeShift31 (object (s.entryCok Q.down)) 1
  let ε : J ⟶ object S' := literalFixedStableRowsTopStalkProjection21 s J' S' top
  let p : J ⟶ A₁ := literalFixedStableRowsTopSourceProjection21 s J' S' top
  letI : IsIso ((qAc R).map ε) := qAc_inverts (R:=R) ε
    (literalFixedStableRowsTopStalkProjection_quasi21 s J' S' top)
  let e : (qAc R).obj J ≅ (qAc R).obj (object S') := asIso ((qAc R).map ε)
  refine ⟨e.inv ≫ (qAc R).map p, ?_⟩
  change e.hom ≫ (e.inv ≫ (qAc R).map p) = (qAc R).map p
  rw [← Category.assoc, e.hom_inv_id, Category.id_comp]

#print axioms literalFixedStableRowsTopConnectingQAc21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
