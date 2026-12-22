import HigherReconstruction.DiagonalBRTVLiteralCokerStableHTwoRead31
import HigherReconstruction.DiagonalBRTVLiteralCokerStableOtherMixedComposition31

/-! The product of two original degree-one arrows. Move the actual
degree -1 inverse marker on the final label across the given
composition by associativity, then apply the verified mixed action
into the unchanged double-suspension Coker. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open DiagonalClasses (cls)
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] [IsLocalRing R]
  {F : P k I} (s : Fibre k R F)
private abbrev literalCokerOneOneTable31 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "L" => literalCokerOneOneTable31 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalCokerStableHTwoRead_compOneOne31 (aAff : Affine F)
    {X Q T : Z2.Label F} (x : (L).Hom X Q 1) (y : (L).Hom Q T 1) :
    let S := literalSignedSuspendLabel21 T
    let SQ := literalSignedSuspendLabel21 Q
    let SS := literalSignedSuspendLabel21 S
    let v : (L).Hom T S (-1) :=
      cls ((L).hom T S) (-1) (literalSuspendFromIdentityCycle21 (algebraMap k (P k I)) T.down)
    let a : (L).Hom Q S 0 := (L).comp (neg_add_cancel (1:ℤ)) v y
    literalCokerStableHTwoRead31 s aAff X T ((L).comp (show (1:ℤ)+1=2 by decide) y x) =
      stableCompAfter31 (literalCokerStableHOneEquiv31 s aAff X Q x)
        (literalCokerStableHZeroEquiv31 s aAff SQ SS (literalCokerSignedSuspendHZero31 (Q:=Q) (T:=S) a)) := by
  let S := literalSignedSuspendLabel21 T
  let SQ := literalSignedSuspendLabel21 Q
  let SS := literalSignedSuspendLabel21 S
  let v : (L).Hom T S (-1) :=
    cls ((L).hom T S) (-1) (literalSuspendFromIdentityCycle21 (algebraMap k (P k I)) T.down)
  let a : (L).Hom Q S 0 := (L).comp (neg_add_cancel (1:ℤ)) v y
  let G := literalCokerStableHOneEquiv31 s aAff X S
  have h : (L).comp (show (-1:ℤ)+2=1 by decide) v ((L).comp (show (1:ℤ)+1=2 by decide) y x) =
      (L).comp (zero_add (1:ℤ)) a x :=
    ((L).reassocH (neg_add_cancel (1:ℤ)) (zero_add (1:ℤ)) (show (1:ℤ)+1=2 by decide)
      (show (-1:ℤ)+2=1 by decide) v y x).symm
  have h₀ :
      G ((L).comp (zero_add (1:ℤ)) a x) =
        stableCompAfter31 (literalCokerStableHOneEquiv31 s aAff X Q x)
          (literalCokerStableHZeroEquiv31 s aAff SQ SS (literalCokerSignedSuspendHZero31 (Q:=Q) (T:=S) a)) :=
    literalCokerStableHOneEquiv_postcompZero31 s aAff (X:=X) (Q:=Q) (T:=S) x a
  calc
    _ = G ((L).comp (show (-1:ℤ)+2=1 by decide) v ((L).comp (show (1:ℤ)+1=2 by decide) y x)) := rfl
    _ = G ((L).comp (zero_add (1:ℤ)) a x) := congrArg G h
    _ = _ := h₀

#print axioms literalCokerStableHTwoRead_compOneOne31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
