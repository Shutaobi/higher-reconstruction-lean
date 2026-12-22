import HigherReconstruction.DiagonalBRTVLiteralStandardCokerFrobeniusConnectingQAc21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftConnectingNegNaturality21

/-! The negative ordinary connector for the same Coker conflation
agrees with its unmodified native connecting roof when the target
signed suspension is identified using the original positive sign
normalization. No claim about the supplied geometric Dist is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain Cochain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (a : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)
local notation "φ₀" => (algebraMap k (P k I))
local notation "A₀" => (s.entryCok T.down)
local notation "J₀" => (s.literalShiftFreeCoh31 T.down)
local notation "S₀" => (s.entryCok (Factor.literalSuspendFactor31 Q.down))
local notation "S₁" => (s.entryCok (Factor.literalSuspendFactor31 T.down))
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalStandardClosedCokerFrobeniusSignedStalkMap21 : object S₀ ⟶ object S₁ :=
  SYStalk.StalkComplex.morphism (M:=S₀) (N:=S₁)
    (-(s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a)))

private theorem literalFrobeniusConnectorChain_ext21 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ n z, f.app n z = g.app n z) : f = g := by
  have he : f.app = g.app := funext (fun n => LinearMap.ext (h n))
  cases f
  cases g
  cases he
  rfl

private theorem literalFrobeniusConnector_doubleNeg21 :
    literalStandardClosedCokerFrobeniusSignedStalkMap21 s a ≫
      literalSignedShiftQuotientStalkNeg21 s T =
    (show object S₀ ⟶ object S₁ from SYStalk.StalkComplex.morphism (M:=S₀) (N:=S₁)
      (s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a))) := by
  let u : Chain (object S₀).cochain (object S₁).cochain :=
    literalStandardClosedCokerFrobeniusSignedStalkMap21 s a
  let v : Chain (object S₁).cochain (object S₁).cochain := literalSignedShiftQuotientStalkNeg21 s T
  let d : (S₀).M →ₗ[R] (S₁).M := s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a)
  let w : Chain (object S₀).cochain (object S₁).cochain :=
    SYStalk.StalkComplex.morphism (M:=S₀) (N:=S₁) d
  change Chain.comp v u = w
  apply literalFrobeniusConnectorChain_ext21
  intro n x
  by_cases hn : n = 0
  · subst n
    change - (-(d x)) = d x
    exact neg_neg _
  · exact @Subsingleton.elim ((object S₁).cochain.X n)
      (SYStalk.StalkComplex.nonzero_degree_trivial S₁ n hn) _ _

variable [Fintype I] (aAff : Affine F)

theorem literalStandardClosedCoker_frobeniusSignedQPerf21 :
    (qAc R ⋙ qPerf31 R).map (literalStandardClosedCokerFrobeniusSignedStalkMap21 s a) ≫
      (qPerf31 R).map (literalFixedStableRowsTopConnectingQAc21 s (Q:=T) J₀ S₁
        (literalSignedShiftSlice21 s T aAff)).1 ≫
      (qAc R ⋙ qPerf31 R).map (literalStalkShiftOneNegIso21 A₀).hom =
    (qPerf31 R).map (literalFixedStableRowsTopConnectingQAc21 s (Q:=T) (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down) S₀
        (literalNativeClosedCokerBottomSlice21 s a aAff.nonzerodivisor)).1 := by
  let L := qAc R
  let P := qPerf31 R
  let u : object S₀ ⟶ object S₁ := literalStandardClosedCokerFrobeniusSignedStalkMap21 s a
  let v : object S₁ ⟶ object S₁ := literalSignedShiftQuotientStalkNeg21 s T
  let w : object S₀ ⟶ object S₁ := SYStalk.StalkComplex.morphism (M:=S₀) (N:=S₁)
    (s.onLiteralClosedCoker31 (literalSignedSuspendClosedMap21 φ₀ a))
  let n : nativeShift31 (object A₀) 1 ⟶ nativeShift31 (object A₀) 1 :=
    (literalStalkShiftOneNegIso21 A₀).hom
  let top := literalSignedShiftSlice21 s T aAff
  let bot := literalNativeClosedCokerBottomSlice21 s a aAff.nonzerodivisor
  let δ := (literalFixedStableRowsTopConnectingQAc21 s (Q:=T) J₀ S₁ top).1
  let δ' := (literalFixedStableRowsTopConnectingQAc21 s (Q:=T) (s.entryCok (literalStandardConeOfClosed21 φ₀ a).down) S₀ bot).1
  have hs : L.map v ≫ δ = δ ≫ L.map n := literalSignedShiftConnecting_negNaturalityQAc21 s T aAff
  have hd : L.map w ≫ δ = δ' := literalStandardClosedCoker_frobeniusConnectingQAc21 s a aAff
  have hdneg : u ≫ v = w := literalFrobeniusConnector_doubleNeg21 s a
  have h : L.map u ≫ δ ≫ L.map n = δ' := by
    calc
      _ = L.map u ≫ L.map v ≫ δ := by rw [hs]
      _ = (L.map u ≫ L.map v) ≫ δ := (Category.assoc _ _ _).symm
      _ = L.map (u ≫ v) ≫ δ := by rw [Functor.map_comp L u v]
      _ = L.map w ≫ δ := by rw [hdneg]
      _ = _ := hd
  change P.map (L.map u) ≫ P.map δ ≫ P.map (L.map n) = P.map δ'
  calc
    _ = P.map (L.map u ≫ δ ≫ L.map n) := by
      rw [Functor.map_comp P (L.map u) (δ ≫ L.map n),
        Functor.map_comp P δ (L.map n)]
    _ = _ := congrArg (fun t => P.map t) h

#print axioms literalStandardClosedCokerFrobeniusSignedStalkMap21
#print axioms literalStandardClosedCoker_frobeniusSignedQPerf21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
