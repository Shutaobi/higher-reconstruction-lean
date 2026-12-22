import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeRightCompare21
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31

/-! Lift the actual shifted-source sign of the two joint-cone legs to
a chain-map square. Its negative suffix is an actual linear chain map,
not notation for addition or negation in either localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
open CategoryTheory BoundedCoh
open DiagonalTower (Chain)
universe u
variable {R : Type u} [CommRing R] {A B : Coh R}

def ordinaryStalkConeNegativeSourceProjection21 (f : A.M →ₗ[R] B.M) :
    ordinaryStalkCone31 f ⟶ nativeShift31 (object A) 1 :=
  (show Chain (ordinaryStalkCone31 f).cochain (nativeShift31 (object A) 1).cochain from {
    app i := -(LinearMap.snd R ((object B).cochain.X i) ((object A).cochain.X (i+1)))
    comm i := by
      rintro ⟨_,x⟩
      change (nativeShift31 (object A) 1).cochain.d i (-x) =
        -(-(object A).cochain.d (i+1) x)
      rw [actualNativeShiftOneSigned_d31, map_neg] })

#print axioms ordinaryStalkConeNegativeSourceProjection21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain Cochain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private theorem literalJointStalkConeSourceChain_ext21 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have he : f.app = g.app := funext (fun n => LinearMap.ext (h n))
  cases f
  cases g
  cases he
  rfl

theorem literalJointStalkCone_signedSourceProjection21 :
    literalJointStalkConeRightCompare21 s J' S' top g ≫
        (show ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i ⟶
            nativeShift31 (object (s.entryCok Q.down)) 1 from
          actualNativeChainConeSourceProjection31
            (show object (s.entryCok Q.down) ⟶ object J' from
              SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i)) =
      literalJointStalkConeCompare21 s J' S' top g ≫
        ordinaryStalkConeNegativeSourceProjection21 (A:=s.entryCok Q.down) (B:=s.entryCok T.down) g := by
  let A := s.entryCok Q.down
  let E := literalJointRelationStalkCone21 s J' S' top g
  let J := ordinaryStalkCone31 (M:=A) (N:=J') top.i
  let B := ordinaryStalkCone31 (M:=A) (N:=s.entryCok T.down) g
  let L := nativeShift31 (object A) 1
  let u : Chain E.cochain B.cochain := literalJointStalkConeCompare21 s J' S' top g
  let v : Chain E.cochain J.cochain := literalJointStalkConeRightCompare21 s J' S' top g
  let p : Chain J.cochain L.cochain :=
    actualNativeChainConeSourceProjection31
      (show object A ⟶ object J' from SYStalk.StalkComplex.morphism (M:=A) (N:=J') top.i)
  let q : Chain B.cochain L.cochain :=
    ordinaryStalkConeNegativeSourceProjection21 (A:=A) (B:=s.entryCok T.down) g
  change Chain.comp p v = Chain.comp q u
  apply literalJointStalkConeSourceChain_ext21
  intro i z
  rcases z with ⟨_,x⟩
  change x = -(-x)
  exact (neg_neg x).symm

#print axioms literalJointStalkCone_signedSourceProjection21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
