import HigherReconstruction.DiagonalBRTVLiteralSignedShiftRowConeSourceRead21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftRowConeQuotientRead21

/-! Naturality of the exact top connecting roofs for one actual closed
a:Q→T. Both cone legs are the already read native maps; cancel only the
quasi projection from the original Q cone in the first quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Fintype I] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 150000

abbrev literalSignedShiftRowConnectingQAc21 (Q : Z2.Label F) (aAff : Affine F) :
    (qAc R).obj (object (s.entryCok (Factor.literalSuspendFactor31 Q.down))) ⟶
      (qAc R).obj (nativeShift31 (object (s.entryCok Q.down)) 1) :=
  (literalFixedStableRowsTopConnectingQAc21 s (s.literalShiftFreeCoh31 Q.down)
      (s.entryCok (Factor.literalSuspendFactor31 Q.down)) (literalSignedShiftSlice21 s Q aAff)).1

theorem literalSignedShiftRowConnecting_naturalQAc21 (aAff : Affine F)
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) :
    (qAc R).map (literalSignedShiftRowQuotientStalkMap21 s a) ≫
      literalSignedShiftRowConnectingQAc21 s T aAff =
    literalSignedShiftRowConnectingQAc21 s Q aAff ≫
      (qAc R).map (literalSignedShiftRowStalkMapOne21 s a) := by
  let L := qAc R
  let K := literalSignedShiftRowConeMap21 s a
  let ε := literalSignedShiftRowConeQuotient21 s Q aAff
  let ε' := literalSignedShiftRowConeQuotient21 s T aAff
  let p := literalSignedShiftRowSourceProjection21 s Q
  let p' := literalSignedShiftRowSourceProjection21 s T
  let w := literalSignedShiftRowQuotientStalkMap21 s a
  let v := literalSignedShiftRowStalkMapOne21 s a
  let δ := literalSignedShiftRowConnectingQAc21 s Q aAff
  let δ' := literalSignedShiftRowConnectingQAc21 s T aAff
  have hq : K ≫ ε' = ε ≫ w := literalSignedShiftRowConeMap_quotientNatural21 s aAff a
  have hp : K ≫ p' = p ≫ v := literalSignedShiftRowConeMap_sourceNatural21 s a
  have hδ : L.map ε ≫ δ = L.map p :=
    (literalFixedStableRowsTopConnectingQAc21 s (s.literalShiftFreeCoh31 Q.down)
      (s.entryCok (Factor.literalSuspendFactor31 Q.down)) (literalSignedShiftSlice21 s Q aAff)).2
  have hδ' : L.map ε' ≫ δ' = L.map p' :=
    (literalFixedStableRowsTopConnectingQAc21 s (s.literalShiftFreeCoh31 T.down)
      (s.entryCok (Factor.literalSuspendFactor31 T.down)) (literalSignedShiftSlice21 s T aAff)).2
  letI : IsIso (L.map ε) := qAc_inverts (R:=R) ε
    (literalFixedStableRowsTopStalkProjection_quasi21 s (s.literalShiftFreeCoh31 Q.down)
      (s.entryCok (Factor.literalSuspendFactor31 Q.down)) (literalSignedShiftSlice21 s Q aAff))
  change L.map w ≫ δ' = δ ≫ L.map v
  apply (cancel_epi (L.map ε)).mp
  calc
    _ = (L.map ε ≫ L.map w) ≫ δ' := (Category.assoc _ _ _).symm
    _ = L.map (ε ≫ w) ≫ δ' := by rw [Functor.map_comp L ε w]
    _ = L.map (K ≫ ε') ≫ δ' := by rw [hq]
    _ = L.map K ≫ L.map ε' ≫ δ' := by rw [Functor.map_comp L K ε',Category.assoc]
    _ = L.map K ≫ L.map p' := by rw [hδ']
    _ = L.map (K ≫ p') := (Functor.map_comp L K p').symm
    _ = L.map (p ≫ v) := by rw [hp]
    _ = L.map p ≫ L.map v := Functor.map_comp L p v
    _ = (L.map ε ≫ δ) ≫ L.map v := by rw [hδ]
    _ = _ := Category.assoc _ _ _

#print axioms literalSignedShiftRowConnecting_naturalQAc21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
