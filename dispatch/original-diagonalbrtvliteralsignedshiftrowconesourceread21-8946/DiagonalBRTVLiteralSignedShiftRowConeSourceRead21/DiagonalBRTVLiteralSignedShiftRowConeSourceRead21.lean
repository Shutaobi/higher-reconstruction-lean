import HigherReconstruction.DiagonalBRTVLiteralSignedShiftRowConeMap21
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31
import HigherReconstruction.DiagonalBRTVNativeIntegralShiftChain31

/-! The actual same-arrow map of the two signed j-cones intertwines their
second projections by the original Coker chain map shifted by one.
There is no independently chosen matrix on either shift endpoint. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain Cochain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ₀" => (algebraMap k (P k I))
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 150000

abbrev literalSignedShiftRowSourceProjection21 (Q : Z2.Label F) :
    literalSignedShiftRowCone21 s Q ⟶ nativeShift31 (object (s.entryCok Q.down)) 1 :=
  actualNativeChainConeSourceProjection31
    (show object (s.entryCok Q.down) ⟶ object (s.literalShiftFreeCoh31 Q.down) from
      SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.literalShiftFreeCoh31 Q.down)
        (literalShiftInclR31 s Q.down))

abbrev literalSignedShiftRowStalkMapOne21 (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) :
    nativeShift31 (object (s.entryCok Q.down)) 1 ⟶ nativeShift31 (object (s.entryCok T.down)) 1 :=
  nativeShiftChain31 (A:=object (s.entryCok Q.down)) (B:=object (s.entryCok T.down))
    (SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down)
      (s.onLiteralClosedCoker31 a)) 1

private theorem literalSignedRowSourceChain_ext21 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have he : f.app = g.app := funext (fun n => LinearMap.ext (h n))
  cases f
  cases g
  cases he
  rfl

theorem literalSignedShiftRowConeMap_sourceNatural21 (a : (Z2.literal φ₀ F).dg.ZMap Q T 0) :
    literalSignedShiftRowConeMap21 s a ≫ literalSignedShiftRowSourceProjection21 s T =
      literalSignedShiftRowSourceProjection21 s Q ≫ literalSignedShiftRowStalkMapOne21 s a := by
  let E := literalSignedShiftRowCone21 s Q
  let E' := literalSignedShiftRowCone21 s T
  let A₁ := nativeShift31 (object (s.entryCok Q.down)) 1
  let B₁ := nativeShift31 (object (s.entryCok T.down)) 1
  let K : Chain E.cochain E'.cochain := literalSignedShiftRowConeMap21 s a
  let p : Chain E.cochain A₁.cochain := literalSignedShiftRowSourceProjection21 s Q
  let p' : Chain E'.cochain B₁.cochain := literalSignedShiftRowSourceProjection21 s T
  let v : Chain A₁.cochain B₁.cochain := literalSignedShiftRowStalkMapOne21 s a
  change Chain.comp p' K = Chain.comp v p
  apply literalSignedRowSourceChain_ext21
  intro n z
  rcases z with ⟨b,x⟩
  let u := (SYStalk.StalkComplex.morphism (M:=s.literalShiftFreeCoh31 Q.down)
      (N:=s.literalShiftFreeCoh31 T.down) (literalClosedOddFreeShiftMapR21 s a)).app n b
  have h : K.app n (b,x) = (u,v.app n x) := literalSignedShiftRowConeMap_app21 s a n b x
  change p'.app n (K.app n (b,x)) = v.app n (p.app n (b,x))
  exact (congrArg (p'.app n) h).trans (show p'.app n (u,v.app n x) = v.app n (p.app n (b,x)) from rfl)

#print axioms literalSignedShiftRowConeMap_sourceNatural21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
