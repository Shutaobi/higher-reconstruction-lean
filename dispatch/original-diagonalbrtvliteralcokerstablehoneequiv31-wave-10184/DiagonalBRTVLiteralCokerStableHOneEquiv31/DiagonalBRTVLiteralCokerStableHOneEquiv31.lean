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

private theorem literalCokerPostOne_clsCompIdent31
    {k : Type u} [Field k] {O : Type w} (L : Table.{u,v,w} k O)
    {A B : O} {i j : ℤ} (e : i+j=0)
    (x : L.ZMap B A i) (y : L.ZMap A B j)
    (h : L.zcomp e x y = (⟨L.id A,L.closed A⟩ : L.ZMap A A 0)) :
    L.comp e (cls (L.hom B A) i x) (cls (L.hom A B) j y) = L.ident A :=
  (L.comp_cls e x y).trans (congrArg (fun z : L.ZMap A A 0 => cls (L.hom A A) 0 z) h)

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

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}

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

private def literalCokerStableOnePosCycle31 (T : Z2.Label F) :
    (LO).ZMap (literalCokerStableOneShiftLabel31 T) T 1 :=
  literalSuspendToIdentityCycle21 φ₀ T.down

private def literalCokerStableOneNegCycle31 (T : Z2.Label F) :
    (LO).ZMap T (literalCokerStableOneShiftLabel31 T) (-1) :=
  literalSuspendFromIdentityCycle21 φ₀ T.down

private def literalCokerStableOnePosClass31 (T : Z2.Label F) :
    (LO).Hom (literalCokerStableOneShiftLabel31 T) T 1 :=
  cls ((LO).hom (literalCokerStableOneShiftLabel31 T) T) 1 (literalCokerStableOnePosCycle31 T)

private def literalCokerStableOneNegClass31 (T : Z2.Label F) :
    (LO).Hom T (literalCokerStableOneShiftLabel31 T) (-1) :=
  cls ((LO).hom T (literalCokerStableOneShiftLabel31 T)) (-1) (literalCokerStableOneNegCycle31 T)

private theorem literalCokerStableOne_posNegCycle31 (T : Z2.Label F) :
    (LO).zcomp (add_neg_cancel (1:ℤ)) (literalCokerStableOnePosCycle31 T)
      (literalCokerStableOneNegCycle31 T) =
      (⟨(LO).id T,(LO).closed T⟩ : (LO).ZMap T T 0) := by
  rcases T with ⟨U⟩
  exact literalSuspendIdentityCompAtOriginal21 φ₀ U

private theorem literalCokerStableOne_negPosCycle31 (T : Z2.Label F) :
    let S := literalCokerStableOneShiftLabel31 T
    (LO).zcomp (neg_add_cancel (1:ℤ)) (literalCokerStableOneNegCycle31 T)
      (literalCokerStableOnePosCycle31 T) =
      (⟨(LO).id S,(LO).closed S⟩ : (LO).ZMap S S 0) := by
  rcases T with ⟨U⟩
  exact literalSuspendIdentityCompAtSuspended21 φ₀ U

private theorem literalCokerStableOne_posNegClass31 (T : Z2.Label F) :
    (LO).comp (add_neg_cancel (1:ℤ)) (literalCokerStableOnePosClass31 T)
      (literalCokerStableOneNegClass31 T) = (LO).ident T :=
  literalCokerPostOne_clsCompIdent31 (LO) (add_neg_cancel (1:ℤ))
    (literalCokerStableOnePosCycle31 T) (literalCokerStableOneNegCycle31 T)
    (literalCokerStableOne_posNegCycle31 T)

private theorem literalCokerStableOne_negPosClass31 (T : Z2.Label F) :
    (LO).comp (neg_add_cancel (1:ℤ)) (literalCokerStableOneNegClass31 T)
      (literalCokerStableOnePosClass31 T) = (LO).ident (literalCokerStableOneShiftLabel31 T) :=
  literalCokerPostOne_clsCompIdent31 (LO) (neg_add_cancel (1:ℤ))
    (literalCokerStableOneNegCycle31 T) (literalCokerStableOnePosCycle31 T)
    (literalCokerStableOne_negPosCycle31 T)

private def literalCokerStableOneToShift31 (X T : Z2.Label F) :
    (LO).Hom X T 1 ≃+ (LO).Hom X (literalCokerStableOneShiftLabel31 T) 0 :=
  literalCokerPostOneEquivOfInverse31 (LO) (A:=X)
    (literalCokerStableOnePosClass31 T) (literalCokerStableOneNegClass31 T)
    (literalCokerStableOne_posNegClass31 T) (literalCokerStableOne_negPosClass31 T)

private def literalCokerStableOneCycleClass31 (X T : Z2.Label F) (z : (LO).ZMap X T (0+1)) :
    (LO).Hom X T 1 :=
  cls ((LO).hom X T) (0+1) z

private def literalCokerStableOnePostCycle31 (X T : Z2.Label F) (z : (LO).ZMap X T (0+1)) :
    (LO).ZMap X (literalCokerStableOneShiftLabel31 T) 0 :=
  literalPostcomposeSignedSuspension31 φ₀ T.down X z

private theorem literalCokerStableOneToShift_onCycle31
    (X T : Z2.Label F) (z : (LO).ZMap X T (0+1)) :
    literalCokerStableOneToShift31 X T (literalCokerStableOneCycleClass31 X T z) =
      Table.degreeZero (literalCokerStableOnePostCycle31 X T z) := by
  rcases T with ⟨U⟩
  exact literalPostcomposeSignedSuspension_class31 φ₀ U X z

variable [Fintype I] [IsLocalRing R] (s : Fibre k R F)

def literalCokerStableHOneEquiv31 (aAff : Affine F) (X T : Z2.Label F) :
    (LO).Hom X T 1 ≃+ sHom R (s.entryCok X.down).M
      (s.entryCok (Factor.literalSuspendFactor31 T.down)).M :=
  (literalCokerStableOneToShift31 X T).trans
    (literalCokerStableHZeroEquiv31 s aAff X (literalCokerStableOneShiftLabel31 T))

private def literalCokerStableOneOnCycle31 (aAff : Affine F) (X T : Z2.Label F)
    (z : (LO).ZMap X T (0+1)) :
    sHom R (s.entryCok X.down).M (s.entryCok (Factor.literalSuspendFactor31 T.down)).M :=
  literalCokerStableHOneEquiv31 s aAff X T (literalCokerStableOneCycleClass31 X T z)

private def literalCokerStableOneViaPost31 (X T : Z2.Label F) (z : (LO).ZMap X T (0+1)) :
    sHom R (s.entryCok X.down).M (s.entryCok (Factor.literalSuspendFactor31 T.down)).M :=
  literalCokerThroughOnCycles31 s (literalCokerStableOnePostCycle31 X T z)

theorem literalCokerStableHOneEquiv_class31 (aAff : Affine F) (X T : Z2.Label F)
    (z : (LO).ZMap X T (0+1)) :
    literalCokerStableOneOnCycle31 s aAff X T z = literalCokerStableOneViaPost31 s X T z := by
  let S : Z2.Label F := literalCokerStableOneShiftLabel31 T
  let E : (LO).Hom X S 0 → sHom R (s.entryCok X.down).M (s.entryCok S.down).M :=
    literalCokerStableHZeroEquiv31 s aAff X S
  let x : (LO).Hom X T 1 := literalCokerStableOneCycleClass31 X T z
  let p : (LO).ZMap X S 0 := literalCokerStableOnePostCycle31 X T z
  have h₁ : literalCokerStableOneToShift31 X T x = Table.degreeZero p :=
    literalCokerStableOneToShift_onCycle31 X T z
  have h₀ : E (Table.degreeZero p) = literalCokerThroughOnCycles31 s p :=
    literalCokerStableHZeroEquiv_class31 s aAff p
  have hL : literalCokerStableOneOnCycle31 s aAff X T z =
      E (literalCokerStableOneToShift31 X T x) := rfl
  have hR : literalCokerStableOneViaPost31 s X T z = literalCokerThroughOnCycles31 s p := rfl
  exact hL.trans ((congrArg E h₁).trans (h₀.trans hR.symm))

theorem literalCokerStableHOneEquiv_positiveMarker31 (aAff : Affine F) (T : Z2.Label F) :
    let S := literalCokerStableOneShiftLabel31 T
    literalCokerStableHOneEquiv31 s aAff S T
      (cls ((LO).hom S T) 1 (literalSuspendToIdentityCycle21 φ₀ T.down)) =
      (sNulls R (s.entryCok S.down).M (s.entryCok S.down).M).mkQ LinearMap.id := by
  let S : Z2.Label F := literalCokerStableOneShiftLabel31 T
  let z : (LO).ZMap S T (0+1) := literalCokerStableOnePosCycle31 T
  let p : (LO).ZMap S S 0 := literalCokerStableOnePostCycle31 S T z
  let one : (LO).ZMap S S 0 := literalClosedOne31 φ₀ S
  let N : Submodule R ((s.entryCok S.down).M →ₗ[R] (s.entryCok S.down).M) :=
    sNulls R (s.entryCok S.down).M (s.entryCok S.down).M
  have hp : p = one := literalCokerStableOne_negPosCycle31 T
  have hRead : literalCokerStableOneOnCycle31 s aAff S T z = literalCokerThroughOnCycles31 s p :=
    literalCokerStableHOneEquiv_class31 s aAff S T z
  have hOn : s.onLiteralClosedCoker31 one =
      (LinearMap.id : (s.entryCok S.down).M →ₗ[R] (s.entryCok S.down).M) := by
    simp only [one,s.onLiteralClosedCoker_one31]
  have hClass : literalCokerThroughOnCycles31 s one = N.mkQ LinearMap.id :=
    congrArg (fun f : (s.entryCok S.down).M →ₗ[R] (s.entryCok S.down).M => N.mkQ f) hOn
  change literalCokerStableOneOnCycle31 s aAff S T z = N.mkQ LinearMap.id
  exact hRead.trans ((congrArg (fun q : (LO).ZMap S S 0 => literalCokerThroughOnCycles31 s q) hp).trans hClass)

#print axioms literalCokerPostOneEquivOfInverse31
#print axioms literalCokerStableHOneEquiv31
#print axioms literalCokerStableHOneEquiv_class31
#print axioms literalCokerStableHOneEquiv_positiveMarker31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
