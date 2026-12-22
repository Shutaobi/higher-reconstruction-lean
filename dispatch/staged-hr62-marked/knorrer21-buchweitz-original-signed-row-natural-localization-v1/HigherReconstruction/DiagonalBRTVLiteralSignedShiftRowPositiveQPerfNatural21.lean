import HigherReconstruction.DiagonalBRTVLiteralSignedShiftRowConnectingQAcNatural21
import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsQPerfPositiveRight21

/-! One literal degree-zero closed arrow commutes with the selected
positive suspension comparisons. The −id is handled on the actual
same native shifted complexes before localization; no additive law for
a bare quotient and no geometric triangle functor is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain Cochain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 150000

private theorem literalSignedRowNegChain_ext21 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have he : f.app = g.app := funext (fun n => LinearMap.ext (h n))
  cases f
  cases g
  cases he
  rfl

theorem literalSignedShiftRowStalkMapOne_commutesNeg21 (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) :
    literalSignedShiftRowStalkMapOne21 s a ≫ (literalStalkShiftOneNegIso21 (s.entryCok T.down)).hom =
      (literalStalkShiftOneNegIso21 (s.entryCok Q.down)).hom ≫ literalSignedShiftRowStalkMapOne21 s a := by
  let A := s.entryCok Q.down
  let B := s.entryCok T.down
  let X := nativeShift31 (object A) 1
  let Y := nativeShift31 (object B) 1
  let v : Chain X.cochain Y.cochain := literalSignedShiftRowStalkMapOne21 s a
  let nX : Chain X.cochain X.cochain := (literalStalkShiftOneNegIso21 A).hom
  let nY : Chain Y.cochain Y.cochain := (literalStalkShiftOneNegIso21 B).hom
  change Chain.comp nY v = Chain.comp v nX
  apply literalSignedRowNegChain_ext21
  intro n z
  change -(v.app n z) = v.app n (-z)
  exact (map_neg (v.app n) z).symm

variable [Fintype I]

abbrev literalSignedShiftRowPositiveSuspensionIso21 (Q : Z2.Label F) (aAff : Affine F)
    [Module.Projective R (s.literalShiftFreeCoh31 Q.down).M] :
    (qAc R ⋙ qPerf31 R).obj (object (s.entryCok (Factor.literalSuspendFactor31 Q.down))) ≅
      (qAc R ⋙ qPerf31 R).obj (nativeShift31 (object (s.entryCok Q.down)) 1) :=
  literalFixedStableRowsPositiveSuspensionIso21 s (s.literalShiftFreeCoh31 Q.down)
    (s.entryCok (Factor.literalSuspendFactor31 Q.down)) (literalSignedShiftSlice21 s Q aAff)

theorem literalSignedShiftRowPositive_naturalQPerf21 (aAff : Affine F)
    (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) :
    letI : Module.Projective R (s.literalShiftFreeCoh31 Q.down).M :=
      literalShiftFreeCoh_projective21 s Q.down
    letI : Module.Projective R (s.literalShiftFreeCoh31 T.down).M :=
      literalShiftFreeCoh_projective21 s T.down;
    (qAc R ⋙ qPerf31 R).map (literalSignedShiftRowQuotientStalkMap21 s a) ≫
      (literalSignedShiftRowPositiveSuspensionIso21 s T aAff).hom =
    (literalSignedShiftRowPositiveSuspensionIso21 s Q aAff).hom ≫
      (qAc R ⋙ qPerf31 R).map (literalSignedShiftRowStalkMapOne21 s a) := by
  letI : Module.Projective R (s.literalShiftFreeCoh31 Q.down).M :=
    literalShiftFreeCoh_projective21 s Q.down
  letI : Module.Projective R (s.literalShiftFreeCoh31 T.down).M :=
    literalShiftFreeCoh_projective21 s T.down
  let L : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let w := literalSignedShiftRowQuotientStalkMap21 s a
  let v := literalSignedShiftRowStalkMapOne21 s a
  let δ := literalSignedShiftRowConnectingQAc21 s Q aAff
  let δ' := literalSignedShiftRowConnectingQAc21 s T aAff
  let ν := (literalStalkShiftOneNegIso21 (s.entryCok Q.down)).hom
  let ν' := (literalStalkShiftOneNegIso21 (s.entryCok T.down)).hom
  let F₀ := qPerf31 R
  have hAc : (qAc R).map w ≫ δ' = δ ≫ (qAc R).map v :=
    literalSignedShiftRowConnecting_naturalQAc21 s aAff a
  have hPerf : L.map w ≫ F₀.map δ' = F₀.map δ ≫ L.map v := by
    calc
      _ = F₀.map ((qAc R).map w ≫ δ') :=
        (Functor.map_comp F₀ ((qAc R).map w) δ').symm
      _ = F₀.map (δ ≫ (qAc R).map v) := by rw [hAc]
      _ = _ := Functor.map_comp F₀ δ ((qAc R).map v)
  have hν : v ≫ ν' = ν ≫ v := literalSignedShiftRowStalkMapOne_commutesNeg21 s a
  have hνL : L.map v ≫ L.map ν' = L.map ν ≫ L.map v := by
    calc
      _ = L.map (v ≫ ν') := (Functor.map_comp L v ν').symm
      _ = L.map (ν ≫ v) := by rw [hν]
      _ = _ := Functor.map_comp L ν v
  change L.map w ≫ F₀.map δ' ≫ L.map ν' =
    (F₀.map δ ≫ L.map ν) ≫ L.map v
  calc
    _ = (L.map w ≫ F₀.map δ') ≫ L.map ν' := (Category.assoc _ _ _).symm
    _ = (F₀.map δ ≫ L.map v) ≫ L.map ν' := by rw [hPerf]
    _ = F₀.map δ ≫ L.map v ≫ L.map ν' := Category.assoc _ _ _
    _ = F₀.map δ ≫ L.map ν ≫ L.map v := by rw [hνL]
    _ = _ := (Category.assoc _ _ _).symm

#print axioms literalSignedShiftRowStalkMapOne_commutesNeg21
#print axioms literalSignedShiftRowPositive_naturalQPerf21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
