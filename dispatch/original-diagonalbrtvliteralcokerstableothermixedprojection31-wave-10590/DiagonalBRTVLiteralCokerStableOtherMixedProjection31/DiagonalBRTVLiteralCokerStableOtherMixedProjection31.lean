import HigherReconstruction.DiagonalBRTVLiteralCokerStableOtherMixedComposition31

/-! Apply the exact raw negative-marker equality to the checked
stable Coker reads. Both ends are typed before evaluating the
quotient maps; the original signed shift and arrows are unchanged. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open DiagonalClasses (cls)
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] [IsLocalRing R]
  {F : P k I} (s : Fibre k R F)
private abbrev literalCokerStableOtherMixedTable31 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "𝒯" => literalCokerStableOtherMixedTable31 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private def literalCokerOtherMixed_postNeg31 {X T : Z2.Label F} (z : (𝒯).Hom X T 1) :
    (𝒯).Hom X (literalSignedSuspendLabel21 T) 0 :=
  (𝒯).comp (neg_add_cancel (1:ℤ))
    (cls ((𝒯).hom T (literalSignedSuspendLabel21 T)) (-1)
      (literalSuspendFromIdentityCycle21 (algebraMap k (P k I)) T.down)) z

private theorem literalCokerOtherMixed_hOneRead31 (aAff : Affine F)
    {X T : Z2.Label F} (z : (𝒯).Hom X T 1) :
    literalCokerStableHOneEquiv31 s aAff X T z =
      literalCokerStableHZeroEquiv31 s aAff X (literalSignedSuspendLabel21 T)
        (literalCokerOtherMixed_postNeg31 (F:=F) (X:=X) (T:=T) z) := rfl

private def literalCokerOtherMixed_lhs31 (aAff : Affine F) {X Q T : Z2.Label F}
    (z : (𝒯).Hom X Q 1) (a : (𝒯).Hom Q T 0) :
    StableHom R (s.entryCok X.down).M (s.entryCok (literalSignedSuspendLabel21 T).down).M :=
  literalCokerStableHOneEquiv31 s aAff X T ((𝒯).comp (zero_add (1:ℤ)) a z)

private def literalCokerOtherMixed_rhs31 (aAff : Affine F) {X Q T : Z2.Label F}
    (z : (𝒯).Hom X Q 1) (a : (𝒯).Hom Q T 0) :
    StableHom R (s.entryCok X.down).M (s.entryCok (literalSignedSuspendLabel21 T).down).M :=
  let SQ := literalSignedSuspendLabel21 Q
  let ST := literalSignedSuspendLabel21 T
  let aS : (𝒯).Hom SQ ST 0 := literalCokerSignedSuspendHZero31 (F:=F) (Q:=Q) (T:=T) a
  stableCompAfter31 (R:=R) (M:=(s.entryCok X.down).M) (N:=(s.entryCok SQ.down).M)
    (P:=(s.entryCok ST.down).M)
    (literalCokerStableHOneEquiv31 s aAff X Q z) (literalCokerStableHZeroEquiv31 s aAff SQ ST aS)

theorem literalCokerStableHOneEquiv_postcompZero31 (aAff : Affine F)
    {X Q T : Z2.Label F} (z : (𝒯).Hom X Q 1) (a : (𝒯).Hom Q T 0) :
    literalCokerOtherMixed_lhs31 s aAff (X:=X) (Q:=Q) (T:=T) z a =
      literalCokerOtherMixed_rhs31 s aAff (X:=X) (Q:=Q) (T:=T) z a := by
  let SQ := literalSignedSuspendLabel21 Q
  let ST := literalSignedSuspendLabel21 T
  let aS : (𝒯).Hom SQ ST 0 := literalCokerSignedSuspendHZero31 (F:=F) (Q:=Q) (T:=T) a
  let p : (𝒯).Hom X SQ 0 := literalCokerOtherMixed_postNeg31 (F:=F) (X:=X) (T:=Q) z
  let q : (𝒯).Hom X ST 0 :=
    literalCokerOtherMixed_postNeg31 (F:=F) (X:=X) (T:=T) ((𝒯).comp (zero_add (1:ℤ)) a z)
  let FXQ := literalCokerStableHZeroEquiv31 s aAff X SQ
  let FXT := literalCokerStableHZeroEquiv31 s aAff X ST
  let FQT := literalCokerStableHZeroEquiv31 s aAff SQ ST
  have h₀ : q = (𝒯).comp (zero_add (0:ℤ)) aS p :=
    literalCokerOtherMixed_negativePostcompose31 (F:=F) (X:=X) (Q:=Q) (T:=T) z a
  have h₁ : literalCokerOtherMixed_lhs31 s aAff (X:=X) (Q:=Q) (T:=T) z a = FXT q :=
    literalCokerOtherMixed_hOneRead31 s aAff (X:=X) (T:=T) ((𝒯).comp (zero_add (1:ℤ)) a z)
  have h₂ : literalCokerStableHOneEquiv31 s aAff X Q z = FXQ p :=
    literalCokerOtherMixed_hOneRead31 s aAff (X:=X) (T:=Q) z
  calc
    _ = FXT q := h₁
    _ = FXT ((𝒯).comp (zero_add (0:ℤ)) aS p) := congrArg FXT h₀
    _ = stableCompAfter31 (FXQ p) (FQT aS) :=
      literalCokerStableHZeroEquiv_comp31 s aAff (X:=X) (Y:=SQ) (Z:=ST) p aS
    _ = _ := congrArg (fun q => stableCompAfter31 q (FQT aS)) h₂.symm

#print axioms literalCokerStableHOneEquiv_postcompZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
