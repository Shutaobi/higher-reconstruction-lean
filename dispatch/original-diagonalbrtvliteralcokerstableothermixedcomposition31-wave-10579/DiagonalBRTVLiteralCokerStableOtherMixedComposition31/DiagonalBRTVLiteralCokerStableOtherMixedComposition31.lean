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
universe u v w
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private theorem cokerOtherMixed_closedCore31 {k : Type u} [Field k] {O : Type w}
    (K : Table.{u,v,w} k O) (Q T SQ ST : O) (a : K.ZMap Q T 0)
    (u : K.ZMap SQ Q 1) (v : K.ZMap T ST (-1)) :
    K.comp (neg_add_cancel (1:ℤ)) (cls (K.hom T ST) (-1) v)
      (K.comp (zero_add (1:ℤ)) (cls (K.hom Q T) 0 a) (cls (K.hom SQ Q) 1 u)) =
    cls (K.hom SQ ST) 0
      (K.zcomp (neg_add_cancel (1:ℤ)) v (K.zcomp (zero_add (1:ℤ)) a u)) :=
  (congrArg (fun f : K.Hom SQ T 1 =>
    K.comp (neg_add_cancel (1:ℤ)) (cls (K.hom T ST) (-1) v) f)
    (K.comp_cls (zero_add (1:ℤ)) a u)).trans
      (K.comp_cls (neg_add_cancel (1:ℤ)) v (K.zcomp (zero_add (1:ℤ)) a u))

private theorem cokerOtherMixed_markerInvCore31 {k : Type u} [Field k] {O : Type w}
    (K : Table.{u,v,w} k O) (Q SQ : O) (u : K.ZMap SQ Q 1) (v : K.ZMap Q SQ (-1))
    (huv : K.zcomp (add_neg_cancel (1:ℤ)) u v = (⟨K.id Q,K.closed Q⟩ : K.ZMap Q Q 0)) :
    K.comp (add_neg_cancel (1:ℤ)) (cls (K.hom SQ Q) 1 u) (cls (K.hom Q SQ) (-1) v) =
      K.ident Q :=
  (K.comp_cls (add_neg_cancel (1:ℤ)) u v).trans
    (congrArg (fun f : K.ZMap Q Q 0 => cls (K.hom Q Q) 0 f) huv)

private theorem cokerOtherMixed_negNaturalCore31 {k : Type u} [Field k] {O : Type w}
    (K : Table.{u,v,w} k O) (Q T SQ ST : O) (a : K.Hom Q T 0)
    (u : K.Hom SQ Q 1) (v : K.Hom Q SQ (-1)) (w : K.Hom T ST (-1))
    (h_id : K.comp (add_neg_cancel (1:ℤ)) u v = K.ident Q) :
    K.comp (add_zero (-1:ℤ)) w a =
      K.comp (zero_add (-1:ℤ))
        (K.comp (neg_add_cancel (1:ℤ)) w (K.comp (zero_add (1:ℤ)) a u)) v := by
  symm
  calc
    _ = K.comp (add_zero (-1:ℤ)) w
        (K.comp (add_neg_cancel (1:ℤ)) (K.comp (zero_add (1:ℤ)) a u) v) :=
      K.reassocH (neg_add_cancel (1:ℤ)) (zero_add (-1:ℤ)) (add_neg_cancel (1:ℤ))
        (add_zero (-1:ℤ)) w (K.comp (zero_add (1:ℤ)) a u) v
    _ = K.comp (add_zero (-1:ℤ)) w
        (K.comp (zero_add (0:ℤ)) a (K.comp (add_neg_cancel (1:ℤ)) u v)) :=
      congrArg (fun c : K.Hom Q T 0 => K.comp (add_zero (-1:ℤ)) w c)
        (K.reassocH (zero_add (1:ℤ)) (add_neg_cancel (1:ℤ)) (add_neg_cancel (1:ℤ))
          (zero_add (0:ℤ)) a u v)
    _ = K.comp (add_zero (-1:ℤ)) w (K.comp (zero_add (0:ℤ)) a (K.ident Q)) :=
      congrArg (fun c : K.Hom Q Q 0 =>
        K.comp (add_zero (-1:ℤ)) w (K.comp (zero_add (0:ℤ)) a c)) h_id
    _ = _ := congrArg (fun c : K.Hom Q T 0 => K.comp (add_zero (-1:ℤ)) w c) (K.unitH a).2

private theorem cokerOtherMixed_assocCore31 {k : Type u} [Field k] {O : Type w}
    (K : Table.{u,v,w} k O) (X Q T SQ ST : O) (z : K.Hom X Q 1) (a : K.Hom Q T 0)
    (ash : K.Hom SQ ST 0) (v : K.Hom Q SQ (-1)) (w : K.Hom T ST (-1))
    (h : K.comp (add_zero (-1:ℤ)) w a = K.comp (zero_add (-1:ℤ)) ash v) :
    K.comp (neg_add_cancel (1:ℤ)) w (K.comp (zero_add (1:ℤ)) a z) =
      K.comp (zero_add (0:ℤ)) ash (K.comp (neg_add_cancel (1:ℤ)) v z) := by
  calc
    _ = K.comp (neg_add_cancel (1:ℤ)) (K.comp (add_zero (-1:ℤ)) w a) z :=
      (K.reassocH (add_zero (-1:ℤ)) (neg_add_cancel (1:ℤ)) (zero_add (1:ℤ))
        (neg_add_cancel (1:ℤ)) w a z).symm
    _ = K.comp (neg_add_cancel (1:ℤ)) (K.comp (zero_add (-1:ℤ)) ash v) z :=
      congrArg (fun q : K.Hom Q ST (-1) => K.comp (neg_add_cancel (1:ℤ)) q z)
        h
    _ = _ := K.reassocH (zero_add (-1:ℤ)) (neg_add_cancel (1:ℤ)) (neg_add_cancel (1:ℤ))
      (zero_add (0:ℤ)) ash v z

variable {k I : Type u} [Field k] {F : P k I}
private abbrev literalCokerOtherMixedTable31 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "𝒯" => literalCokerOtherMixedTable31 F
local notation "φ₀" => (algebraMap k (P k I))

private def literalCokerMixedPositiveMarker31 (T : Z2.Label F) :
    (𝒯).Hom (literalSignedSuspendLabel21 T) T 1 :=
  cls ((𝒯).hom (literalSignedSuspendLabel21 T) T) 1 (literalSuspendToIdentityCycle21 φ₀ T.down)

private def literalCokerMixedNegativeMarker31 (T : Z2.Label F) :
    (𝒯).Hom T (literalSignedSuspendLabel21 T) (-1) :=
  cls ((𝒯).hom T (literalSignedSuspendLabel21 T)) (-1)
    (literalSuspendFromIdentityCycle21 φ₀ T.down)

def literalCokerSignedSuspendHZero31 {Q T : Z2.Label F} (a : (𝒯).Hom Q T 0) :
    (𝒯).Hom (literalSignedSuspendLabel21 Q) (literalSignedSuspendLabel21 T) 0 :=
  (𝒯).comp (neg_add_cancel (1:ℤ)) (literalCokerMixedNegativeMarker31 T)
    ((𝒯).comp (zero_add (1:ℤ)) a (literalCokerMixedPositiveMarker31 Q))

theorem literalCokerSignedSuspendHZero_onClosed31 {Q T : Z2.Label F} (a : (𝒯).ZMap Q T 0) :
    literalCokerSignedSuspendHZero31 (F:=F) (Q:=Q) (T:=T) (Table.degreeZero (L:=(𝒯)) a) =
      Table.degreeZero (L:=(𝒯)) (literalSignedSuspendClosedMap21 φ₀ (Q:=Q) (T:=T) a) :=
  cokerOtherMixed_closedCore31 (𝒯) Q T (literalSignedSuspendLabel21 Q)
    (literalSignedSuspendLabel21 T) a
    (literalSuspendToIdentityCycle21 φ₀ Q.down) (literalSuspendFromIdentityCycle21 φ₀ T.down)

private theorem literalCokerMixedMarker_originalInv31 (Q : Z2.Label F) :
    (𝒯).comp (add_neg_cancel (1:ℤ)) (literalCokerMixedPositiveMarker31 Q)
      (literalCokerMixedNegativeMarker31 Q) = (𝒯).ident Q :=
  cokerOtherMixed_markerInvCore31 (𝒯) Q (literalSignedSuspendLabel21 Q)
    (literalSuspendToIdentityCycle21 φ₀ Q.down) (literalSuspendFromIdentityCycle21 φ₀ Q.down)
    (literalSuspendIdentityCompAtOriginal21 φ₀ Q.down)

theorem literalCokerSignedSuspendHZero_negNatural31 {Q T : Z2.Label F} (a : (𝒯).Hom Q T 0) :
    (𝒯).comp (add_zero (-1:ℤ)) (literalCokerMixedNegativeMarker31 T) a =
      (𝒯).comp (zero_add (-1:ℤ)) (literalCokerSignedSuspendHZero31 (F:=F) (Q:=Q) (T:=T) a)
        (literalCokerMixedNegativeMarker31 Q) :=
  cokerOtherMixed_negNaturalCore31 (𝒯) Q T (literalSignedSuspendLabel21 Q)
    (literalSignedSuspendLabel21 T) a
    (literalCokerMixedPositiveMarker31 Q) (literalCokerMixedNegativeMarker31 Q)
    (literalCokerMixedNegativeMarker31 T) (literalCokerMixedMarker_originalInv31 Q)

theorem literalCokerOtherMixed_negativePostcompose31 {X Q T : Z2.Label F}
    (z : (𝒯).Hom X Q 1) (a : (𝒯).Hom Q T 0) :
    (𝒯).comp (neg_add_cancel (1:ℤ)) (literalCokerMixedNegativeMarker31 T)
      ((𝒯).comp (zero_add (1:ℤ)) a z) =
    (𝒯).comp (zero_add (0:ℤ)) (literalCokerSignedSuspendHZero31 (F:=F) (Q:=Q) (T:=T) a)
      ((𝒯).comp (neg_add_cancel (1:ℤ)) (literalCokerMixedNegativeMarker31 Q) z) :=
  cokerOtherMixed_assocCore31 (𝒯) X Q T (literalSignedSuspendLabel21 Q) (literalSignedSuspendLabel21 T)
    z a (literalCokerSignedSuspendHZero31 (F:=F) (Q:=Q) (T:=T) a)
    (literalCokerMixedNegativeMarker31 Q) (literalCokerMixedNegativeMarker31 T)
    (literalCokerSignedSuspendHZero_negNatural31 (F:=F) (Q:=Q) (T:=T) a)

#print axioms literalCokerSignedSuspendHZero31
#print axioms literalCokerSignedSuspendHZero_onClosed31
#print axioms literalCokerSignedSuspendHZero_negNatural31
#print axioms literalCokerOtherMixed_negativePostcompose31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
