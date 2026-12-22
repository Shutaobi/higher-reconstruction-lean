import HigherReconstruction.DiagonalBRTVLiteralCokerStableHZeroEquiv31
import HigherReconstruction.DiagonalBRTVLiteralSignedSuspensionPostcompose31
import HigherReconstruction.DiagonalBRTVLiteralSuspendIdentityCompose21
import HigherReconstruction.DiagonalEnhancementHom

/-! Degree one on the same original literal labels is the ordinary
stable Hom into the *chosen signed* suspension Coker. Postcompose by the
verified degree -1 inverse, not an independently chosen shift. In
particular the actual positive degree-one identity reads as [id]. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
open DiagonalClasses (cls exacts)
universe u v w

private theorem literalCokerShiftPost_add31
    {k : Type u} [Field k] {O : Type w} (L : Table.{u,v,w} k O)
    {A B C : O} {i j n : ℤ} (e : i+j=n)
    (x : L.Hom B C i) (y z : L.Hom A B j) :
    L.comp e x (y+z) = L.comp e x y + L.comp e x z := by
  obtain ⟨a,rfl⟩ := (exacts (L.hom B C) i).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (exacts (L.hom A B) j).mkQ_surjective y
  obtain ⟨c,rfl⟩ := (exacts (L.hom A B) j).mkQ_surjective z
  change L.comp e (cls (L.hom B C) i a) (cls (L.hom A B) j b + cls (L.hom A B) j c) =
    L.comp e (cls (L.hom B C) i a) (cls (L.hom A B) j b) +
    L.comp e (cls (L.hom B C) i a) (cls (L.hom A B) j c)
  rw [← map_add, L.comp_cls,L.comp_cls,L.comp_cls,← map_add]
  exact congrArg (cls (L.hom A C) n) (Subtype.ext (map_add (L.m e a.val) b.val c.val))

private def literalCokerPostOneEquivOfInverse31
    {k : Type u} [Field k] {O : Type w} (L : Table.{u,v,w} k O)
    {A B C : O} (u : L.Hom C B 1) (v : L.Hom B C (-1))
    (hB : L.comp (add_neg_cancel (1:ℤ)) u v = L.ident B)
    (hC : L.comp (neg_add_cancel (1:ℤ)) v u = L.ident C) :
    L.Hom A B 1 ≃+ L.Hom A C 0 where
  toFun x := L.comp (neg_add_cancel (1:ℤ)) v x
  invFun x := L.comp (add_zero (1:ℤ)) u x
  left_inv x := by
    calc
      _ = L.comp (zero_add (1:ℤ)) (L.comp (add_neg_cancel (1:ℤ)) u v) x :=
        (L.reassocH (add_neg_cancel (1:ℤ)) (zero_add (1:ℤ)) (neg_add_cancel (1:ℤ))
          (add_zero (1:ℤ)) u v x).symm
      _ = L.comp (zero_add (1:ℤ)) (L.ident B) x :=
        congrArg (fun z : L.Hom B B 0 => L.comp (zero_add (1:ℤ)) z x) hB
      _ = _ := (L.unitH x).1
  right_inv x := by
    calc
      _ = L.comp (zero_add (0:ℤ)) (L.comp (neg_add_cancel (1:ℤ)) v u) x :=
        (L.reassocH (neg_add_cancel (1:ℤ)) (zero_add (0:ℤ)) (add_zero (1:ℤ))
          (neg_add_cancel (1:ℤ)) v u x).symm
      _ = L.comp (zero_add (0:ℤ)) (L.ident C) x :=
        congrArg (fun z : L.Hom C C 0 => L.comp (zero_add (0:ℤ)) z x) hC
      _ = _ := (L.unitH x).1
  map_add' x y := literalCokerShiftPost_add31 L (neg_add_cancel (1:ℤ)) v x y

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (aAff : Affine F)

local notation "sHom" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.StableHom
local notation "sNulls" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through.nulls
local notation "φ₀" => (algebraMap k (P k I))
private abbrev literalCokerStableOneTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "LO" => literalCokerStableOneTable31 F
private abbrev literalCokerStableOneShiftLabel31 (T : Z2.Label F) : Z2.Label F :=
  ULift.up (Factor.literalSuspendFactor31 T.down)

set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private def literalCokerStableOneToShift31 (X T : Z2.Label F) :
    (LO).Hom X T 1 ≃+ (LO).Hom X (literalCokerStableOneShiftLabel31 T) 0 := by
  let S : Z2.Label F := literalCokerStableOneShiftLabel31 T
  let u : (LO).Hom S T 1 := cls ((LO).hom S T) 1 (literalSuspendToIdentityCycle21 φ₀ T.down)
  let v : (LO).Hom T S (-1) := cls ((LO).hom T S) (-1) (literalSuspendFromIdentityCycle21 φ₀ T.down)
  have hT : (LO).comp (add_neg_cancel (1:ℤ)) u v = (LO).ident T := by
    change (LO).comp (add_neg_cancel (1:ℤ))
      (cls ((LO).hom S T) 1 (literalSuspendToIdentityCycle21 φ₀ T.down))
      (cls ((LO).hom T S) (-1) (literalSuspendFromIdentityCycle21 φ₀ T.down)) = (LO).ident T
    exact ((LO).comp_cls (add_neg_cancel (1:ℤ)) (literalSuspendToIdentityCycle21 φ₀ T.down)
      (literalSuspendFromIdentityCycle21 φ₀ T.down)).trans
      (congrArg (cls ((LO).hom T T) 0) (literalSuspendIdentityCompAtOriginal21 φ₀ T.down))
  have hS : (LO).comp (neg_add_cancel (1:ℤ)) v u = (LO).ident S := by
    change (LO).comp (neg_add_cancel (1:ℤ))
      (cls ((LO).hom T S) (-1) (literalSuspendFromIdentityCycle21 φ₀ T.down))
      (cls ((LO).hom S T) 1 (literalSuspendToIdentityCycle21 φ₀ T.down)) = (LO).ident S
    exact ((LO).comp_cls (neg_add_cancel (1:ℤ)) (literalSuspendFromIdentityCycle21 φ₀ T.down)
      (literalSuspendToIdentityCycle21 φ₀ T.down)).trans
      (congrArg (cls ((LO).hom S S) 0) (literalSuspendIdentityCompAtSuspended21 φ₀ T.down))
  exact literalCokerPostOneEquivOfInverse31 (LO) (A:=X) u v hT hS

def literalCokerStableHOneEquiv31 (X T : Z2.Label F) :
    (LO).Hom X T 1 ≃+ sHom R (s.entryCok X.down).M
      (s.entryCok (Factor.literalSuspendFactor31 T.down)).M :=
  (literalCokerStableOneToShift31 X T).trans
    (literalCokerStableHZeroEquiv31 s aAff X (literalCokerStableOneShiftLabel31 T))

theorem literalCokerStableHOneEquiv_class31 (X T : Z2.Label F) (z : (LO).ZMap X T (0+1)) :
    literalCokerStableHOneEquiv31 s aAff X T (cls ((LO).hom X T) (0+1) z) =
      literalCokerThroughOnCycles31 s (literalPostcomposeSignedSuspension31 φ₀ T.down X z) := by
  let S := literalCokerStableOneShiftLabel31 T
  let p := literalPostcomposeSignedSuspension31 φ₀ T.down X z
  change literalCokerStableHZeroEquiv31 s aAff X S
    ((LO).comp literalSignedSuspensionPostDegree31
      (cls ((LO).hom T S) (-1) (literalSuspendFromIdentityCycle21 φ₀ T.down))
      (cls ((LO).hom X T) (0+1) z)) = literalCokerThroughOnCycles31 s p
  rw [literalPostcomposeSignedSuspension_class31]
  exact literalCokerStableHZeroEquiv_class31 s aAff p

theorem literalCokerStableHOneEquiv_positiveMarker31 (T : Z2.Label F) :
    let S := literalCokerStableOneShiftLabel31 T
    literalCokerStableHOneEquiv31 s aAff S T
      (cls ((LO).hom S T) 1 (literalSuspendToIdentityCycle21 φ₀ T.down)) =
      (sNulls R (s.entryCok S.down).M (s.entryCok S.down).M).mkQ LinearMap.id := by
  let S := literalCokerStableOneShiftLabel31 T
  let one : (LO).ZMap S S 0 := literalClosedOne31 φ₀ S
  have h : literalPostcomposeSignedSuspension31 φ₀ T.down S
      (literalSuspendToIdentityCycle21 φ₀ T.down) = one := by
    change (LO).zcomp (neg_add_cancel (1:ℤ)) (literalSuspendFromIdentityCycle21 φ₀ T.down)
      (literalSuspendToIdentityCycle21 φ₀ T.down) = one
    exact literalSuspendIdentityCompAtSuspended21 φ₀ T.down
  have hRead := literalCokerStableHOneEquiv_class31 s aAff S T
    (literalSuspendToIdentityCycle21 φ₀ T.down)
  rw [h] at hRead
  refine hRead.trans ?_
  change (sNulls R (s.entryCok S.down).M (s.entryCok S.down).M).mkQ
    (s.onLiteralClosedCoker31 one) = _
  simp only [one,s.onLiteralClosedCoker_one31]

#print axioms literalCokerPostOneEquivOfInverse31
#print axioms literalCokerStableHOneEquiv31
#print axioms literalCokerStableHOneEquiv_class31
#print axioms literalCokerStableHOneEquiv_positiveMarker31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
