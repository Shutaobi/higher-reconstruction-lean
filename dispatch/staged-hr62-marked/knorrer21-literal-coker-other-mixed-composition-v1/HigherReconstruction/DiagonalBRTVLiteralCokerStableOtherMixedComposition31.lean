import HigherReconstruction.DiagonalBRTVLiteralCokerStableLowComposition31
import HigherReconstruction.DiagonalBRTVLiteralSignedSuspendClosedMap21

/-! The other mixed degree law for the same literal Coker reads. The
suspended cohomology arrow is formed using the actual signed positive
and negative markers and agrees with the already specified suspended
closed map. Inverse-marker naturality then gives the action of a
degree-zero *second* arrow on a degree-one first arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open DiagonalClasses (cls)
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
universe u
variable {k I : Type u} [Field k] {F : P k I}
private abbrev literalCokerOtherMixedTable31 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "L" => literalCokerOtherMixedTable31 F
local notation "φ₀" => (algebraMap k (P k I))
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private def literalCokerMixedPositiveMarker31 (T : Z2.Label F) :
    (L).Hom (literalSignedSuspendLabel21 T) T 1 :=
  cls ((L).hom (literalSignedSuspendLabel21 T) T) 1 (literalSuspendToIdentityCycle21 φ₀ T.down)

private def literalCokerMixedNegativeMarker31 (T : Z2.Label F) :
    (L).Hom T (literalSignedSuspendLabel21 T) (-1) :=
  cls ((L).hom T (literalSignedSuspendLabel21 T)) (-1)
    (literalSuspendFromIdentityCycle21 φ₀ T.down)

def literalCokerSignedSuspendHZero31 {Q T : Z2.Label F} (a : (L).Hom Q T 0) :
    (L).Hom (literalSignedSuspendLabel21 Q) (literalSignedSuspendLabel21 T) 0 :=
  (L).comp (neg_add_cancel (1:ℤ)) (literalCokerMixedNegativeMarker31 T)
    ((L).comp (zero_add (1:ℤ)) a (literalCokerMixedPositiveMarker31 Q))

theorem literalCokerSignedSuspendHZero_onClosed31 {Q T : Z2.Label F} (a : (L).ZMap Q T 0) :
    literalCokerSignedSuspendHZero31 (Table.degreeZero a) =
      Table.degreeZero (literalSignedSuspendClosedMap21 φ₀ a) := by
  let S := literalSignedSuspendLabel21 Q
  let u := literalSuspendToIdentityCycle21 φ₀ Q.down
  let v := literalCokerMixedNegativeMarker31 T
  let z : (L).ZMap S T (0+1) := (L).zcomp (zero_add (1:ℤ)) a u
  have h : (L).comp (zero_add (1:ℤ)) (Table.degreeZero a) (literalCokerMixedPositiveMarker31 Q) =
      cls ((L).hom S T) (0+1) z :=
    (L).comp_cls (zero_add (1:ℤ)) a u
  change (L).comp (neg_add_cancel (1:ℤ)) v
      ((L).comp (zero_add (1:ℤ)) (Table.degreeZero a) (literalCokerMixedPositiveMarker31 Q)) =
    Table.degreeZero (literalSignedSuspendClosedMap21 φ₀ a)
  calc
    _ = (L).comp (neg_add_cancel (1:ℤ)) v (cls ((L).hom S T) (0+1) z) :=
      congrArg (fun q : (L).Hom S T 1 => (L).comp (neg_add_cancel (1:ℤ)) v q) h
    _ = _ := literalPostcomposeSignedSuspension_class31 φ₀ T.down S z

theorem literalCokerSignedSuspendHZero_negNatural31 {Q T : Z2.Label F} (a : (L).Hom Q T 0) :
    (L).comp (add_zero (-1:ℤ)) (literalCokerMixedNegativeMarker31 T) a =
      (L).comp (zero_add (-1:ℤ)) (literalCokerSignedSuspendHZero31 a)
        (literalCokerMixedNegativeMarker31 Q) := by
  let u := literalCokerMixedPositiveMarker31 Q
  let v := literalCokerMixedNegativeMarker31 Q
  let w := literalCokerMixedNegativeMarker31 T
  have h_id : (L).comp (add_neg_cancel (1:ℤ)) u v = (L).ident Q :=
    ((L).comp_cls (add_neg_cancel (1:ℤ)) (literalSuspendToIdentityCycle21 φ₀ Q.down)
      (literalSuspendFromIdentityCycle21 φ₀ Q.down)).trans
      (congrArg (fun z : (L).ZMap Q Q 0 => cls ((L).hom Q Q) 0 z)
        (literalSuspendIdentityCompAtOriginal21 φ₀ Q.down))
  symm
  change (L).comp (zero_add (-1:ℤ))
    ((L).comp (neg_add_cancel (1:ℤ)) w ((L).comp (zero_add (1:ℤ)) a u)) v =
      (L).comp (add_zero (-1:ℤ)) w a
  calc
    _ = (L).comp (add_zero (-1:ℤ)) w
        ((L).comp (add_neg_cancel (1:ℤ)) ((L).comp (zero_add (1:ℤ)) a u) v) :=
      (L).reassocH (neg_add_cancel (1:ℤ)) (zero_add (-1:ℤ)) (add_neg_cancel (1:ℤ))
        (add_zero (-1:ℤ)) w ((L).comp (zero_add (1:ℤ)) a u) v
    _ = (L).comp (add_zero (-1:ℤ)) w
        ((L).comp (zero_add (0:ℤ)) a ((L).comp (add_neg_cancel (1:ℤ)) u v)) :=
      congrArg (fun c : (L).Hom Q T 0 => (L).comp (add_zero (-1:ℤ)) w c)
        ((L).reassocH (zero_add (1:ℤ)) (add_neg_cancel (1:ℤ)) (add_neg_cancel (1:ℤ))
          (zero_add (0:ℤ)) a u v)
    _ = (L).comp (add_zero (-1:ℤ)) w ((L).comp (zero_add (0:ℤ)) a ((L).ident Q)) :=
      congrArg (fun c : (L).Hom Q Q 0 =>
        (L).comp (add_zero (-1:ℤ)) w ((L).comp (zero_add (0:ℤ)) a c)) h_id
    _ = _ := congrArg (fun c : (L).Hom Q T 0 => (L).comp (add_zero (-1:ℤ)) w c) ((L).unitH a).2

variable {R : Type u} [CommRing R] [Algebra k R] [Fintype I] [IsLocalRing R] (s : Fibre k R F)

theorem literalCokerStableHOneEquiv_postcompZero31 (aAff : Affine F)
    {X Q T : Z2.Label F} (z : (L).Hom X Q 1) (a : (L).Hom Q T 0) :
    literalCokerStableHOneEquiv31 s aAff X T ((L).comp (zero_add (1:ℤ)) a z) =
      stableCompAfter31 (literalCokerStableHOneEquiv31 s aAff X Q z)
        (literalCokerStableHZeroEquiv31 s aAff (literalSignedSuspendLabel21 Q)
          (literalSignedSuspendLabel21 T) (literalCokerSignedSuspendHZero31 a)) := by
  let SQ := literalSignedSuspendLabel21 Q
  let ST := literalSignedSuspendLabel21 T
  let v := literalCokerMixedNegativeMarker31 Q
  let w := literalCokerMixedNegativeMarker31 T
  let a' := literalCokerSignedSuspendHZero31 a
  let p : (L).Hom X SQ 0 := (L).comp (neg_add_cancel (1:ℤ)) v z
  let FQ := literalCokerStableHZeroEquiv31 s aAff X SQ
  let FT := literalCokerStableHZeroEquiv31 s aAff X ST
  let FQT := literalCokerStableHZeroEquiv31 s aAff SQ ST
  let GQ := literalCokerStableHOneEquiv31 s aAff X Q
  let GT := literalCokerStableHOneEquiv31 s aAff X T
  have hQ : GQ z = FQ p := rfl
  have hT (x : (L).Hom X T 1) : GT x = FT ((L).comp (neg_add_cancel (1:ℤ)) w x) := rfl
  have hcomp :
      (L).comp (neg_add_cancel (1:ℤ)) w ((L).comp (zero_add (1:ℤ)) a z) =
        (L).comp (zero_add (0:ℤ)) a' p := calc
    _ = (L).comp (neg_add_cancel (1:ℤ)) ((L).comp (add_zero (-1:ℤ)) w a) z :=
      ((L).reassocH (add_zero (-1:ℤ)) (neg_add_cancel (1:ℤ)) (zero_add (1:ℤ))
        (neg_add_cancel (1:ℤ)) w a z).symm
    _ = (L).comp (neg_add_cancel (1:ℤ)) ((L).comp (zero_add (-1:ℤ)) a' v) z :=
      congrArg (fun q : (L).Hom Q ST (-1) => (L).comp (neg_add_cancel (1:ℤ)) q z)
        (literalCokerSignedSuspendHZero_negNatural31 a)
    _ = _ := (L).reassocH (zero_add (-1:ℤ)) (neg_add_cancel (1:ℤ)) (neg_add_cancel (1:ℤ))
      (zero_add (0:ℤ)) a' v z
  calc
    _ = FT ((L).comp (neg_add_cancel (1:ℤ)) w ((L).comp (zero_add (1:ℤ)) a z)) := hT _
    _ = FT ((L).comp (zero_add (0:ℤ)) a' p) := congrArg FT hcomp
    _ = stableCompAfter31 (FQ p) (FQT a') :=
      literalCokerStableHZeroEquiv_comp31 s aAff p a'
    _ = _ := congrArg (fun q => stableCompAfter31 q (FQT a')) hQ.symm

#print axioms literalCokerSignedSuspendHZero31
#print axioms literalCokerSignedSuspendHZero_onClosed31
#print axioms literalCokerSignedSuspendHZero_negNatural31
#print axioms literalCokerStableHOneEquiv_postcompZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
