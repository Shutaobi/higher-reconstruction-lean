import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsTopConeMiddleReads21

/-! The specified quotient alpha is compared with the same two
native connecting roofs. Cancel the actual quasi denominator epsilon,
not the middle u or a suspension map. No projectivity is needed yet. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q : Z2.Label F}
variable (J J' S S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J.M S.M)
variable (top' : Slice R (s.entryCok Q.down).M J'.M S'.M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalFixedStableRowsTopConnecting_naturalQAc21
    (v : J.M →ₗ[R] J'.M) (hv : ∀ x, v (top.i x) = top'.i x)
    (α : S.M →ₗ[R] S'.M) (hα : ∀ z, α (top.p z) = top'.p (v z)) :
    (qAc R).map
        (show object S ⟶ object S' from SYStalk.StalkComplex.morphism (M:=S) (N:=S') α) ≫
      (literalFixedStableRowsTopConnectingQAc21 s J' S' top').1 =
      (literalFixedStableRowsTopConnectingQAc21 s J S top).1 := by
  let A := s.entryCok Q.down
  let E : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=J) top.i
  let E' : BoundedCoh R := ordinaryStalkCone31 (M:=A) (N:=J') top'.i
  let L := qAc R
  let f : object S ⟶ object S' := SYStalk.StalkComplex.morphism (M:=S) (N:=S') α
  let K : E ⟶ E' := literalFixedStableRowsTopConeMiddleMap21 s J J' S S' top top' v hv
  let ε : E ⟶ object S := literalFixedStableRowsTopStalkProjection21 s J S top
  let ε' : E' ⟶ object S' := literalFixedStableRowsTopStalkProjection21 s J' S' top'
  let p : E ⟶ nativeShift31 (object A) 1 := literalFixedStableRowsTopSourceProjection21 s J S top
  let p' : E' ⟶ nativeShift31 (object A) 1 := literalFixedStableRowsTopSourceProjection21 s J' S' top'
  let δ := (literalFixedStableRowsTopConnectingQAc21 s J S top).1
  let δ' := (literalFixedStableRowsTopConnectingQAc21 s J' S' top').1
  have hq : K ≫ ε' = ε ≫ f :=
    literalFixedStableRowsTopConeMiddle_quotient21 s J J' S S' top top' v hv α hα
  have hp : K ≫ p' = p :=
    literalFixedStableRowsTopConeMiddle_source21 s J J' S S' top top' v hv
  have hδ : L.map ε ≫ δ = L.map p := (literalFixedStableRowsTopConnectingQAc21 s J S top).2
  have hδ' : L.map ε' ≫ δ' = L.map p' := (literalFixedStableRowsTopConnectingQAc21 s J' S' top').2
  letI : IsIso (L.map ε) := qAc_inverts (R:=R) ε
    (literalFixedStableRowsTopStalkProjection_quasi21 s J S top)
  change L.map f ≫ δ' = δ
  apply (cancel_epi (L.map ε)).mp
  calc
    _ = (L.map ε ≫ L.map f) ≫ δ' := (Category.assoc _ _ _).symm
    _ = L.map (ε ≫ f) ≫ δ' := by rw [Functor.map_comp L ε f]
    _ = L.map (K ≫ ε') ≫ δ' := by rw [hq]
    _ = L.map K ≫ L.map ε' ≫ δ' := by rw [Functor.map_comp L K ε', Category.assoc]
    _ = L.map K ≫ L.map p' := by rw [hδ']
    _ = L.map (K ≫ p') := (Functor.map_comp L K p').symm
    _ = L.map p := by rw [hp]
    _ = _ := hδ.symm

#print axioms literalFixedStableRowsTopConnecting_naturalQAc21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
