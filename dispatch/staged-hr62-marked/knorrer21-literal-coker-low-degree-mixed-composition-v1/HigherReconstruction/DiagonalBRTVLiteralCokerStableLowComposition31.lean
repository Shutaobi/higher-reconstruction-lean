import HigherReconstruction.DiagonalBRTVLiteralCokerStableHOneEquiv31
import HigherReconstruction.DiagonalBRTVStableCrossHomComposition31

/-! On the original literal factorization table, the checked Coker reads
preserve composition in degree zero and the action of a degree-zero
first arrow on a degree-one second arrow. The target of the latter
remains the same signed suspension Coker, with the degree -1 inverse
marker of the checked H-one equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open DiagonalClasses (cls exacts)
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] [IsLocalRing R]
  {F : P k I} (s : Fibre k R F)
private abbrev literalCokerLowCompositionTable31 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "L" => literalCokerLowCompositionTable31 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalCokerStableHZeroEquiv_comp31 (aAff : Affine F) {X Y Z : Z2.Label F}
    (a : (L).Hom X Y 0) (b : (L).Hom Y Z 0) :
    literalCokerStableHZeroEquiv31 s aAff X Z ((L).comp (zero_add (0:ℤ)) b a) =
      stableCompAfter31 (literalCokerStableHZeroEquiv31 s aAff X Y a)
        (literalCokerStableHZeroEquiv31 s aAff Y Z b) := by
  obtain ⟨a₀,rfl⟩ := (exacts ((L).hom X Y) 0).mkQ_surjective a
  obtain ⟨b₀,rfl⟩ := (exacts ((L).hom Y Z) 0).mkQ_surjective b
  let c : (L).ZMap X Z 0 := (L).zcomp (zero_add (0:ℤ)) b₀ a₀
  let f : (s.entryCok X.down).M →ₗ[R] (s.entryCok Y.down).M := s.onLiteralClosedCoker31 a₀
  let g : (s.entryCok Y.down).M →ₗ[R] (s.entryCok Z.down).M := s.onLiteralClosedCoker31 b₀
  let V := nulls R (s.entryCok X.down).M (s.entryCok Y.down).M
  let W := nulls R (s.entryCok Y.down).M (s.entryCok Z.down).M
  let N := nulls R (s.entryCok X.down).M (s.entryCok Z.down).M
  have ha : literalCokerStableHZeroEquiv31 s aAff X Y (Table.degreeZero a₀) = V.mkQ f :=
    literalCokerStableHZeroEquiv_class31 s aAff a₀
  have hb : literalCokerStableHZeroEquiv31 s aAff Y Z (Table.degreeZero b₀) = W.mkQ g :=
    literalCokerStableHZeroEquiv_class31 s aAff b₀
  have hcomp : (L).comp (zero_add (0:ℤ)) (Table.degreeZero b₀) (Table.degreeZero a₀) =
      Table.degreeZero c :=
    (L).comp_cls (zero_add (0:ℤ)) b₀ a₀
  have hc : literalCokerThroughOnCycles31 s c = N.mkQ (g.comp f) :=
    congrArg (fun p : (s.entryCok X.down).M →ₗ[R] (s.entryCok Z.down).M => N.mkQ p)
      (s.onLiteralClosedCoker_comp31 b₀ a₀)
  calc
    _ = literalCokerStableHZeroEquiv31 s aAff X Z (Table.degreeZero c) :=
      congrArg (literalCokerStableHZeroEquiv31 s aAff X Z) hcomp
    _ = literalCokerThroughOnCycles31 s c := literalCokerStableHZeroEquiv_class31 s aAff c
    _ = N.mkQ (g.comp f) := hc
    _ = stableCompAfter31 (V.mkQ f) (W.mkQ g) := (stableCompAfter_mkQ31 f g).symm
    _ = _ := congrArg₂ (fun x y => stableCompAfter31 x y) ha.symm hb.symm

theorem literalCokerStableHOneEquiv_precompZero31 (aAff : Affine F)
    {X Y T : Z2.Label F} (a : (L).Hom X Y 0) (z : (L).Hom Y T 1) :
    literalCokerStableHOneEquiv31 s aAff X T ((L).comp (add_zero (1:ℤ)) z a) =
      stableCompAfter31 (literalCokerStableHZeroEquiv31 s aAff X Y a)
        (literalCokerStableHOneEquiv31 s aAff Y T z) := by
  let S : Z2.Label F := ULift.up (Factor.literalSuspendFactor31 T.down)
  let v : (L).Hom T S (-1) :=
    cls ((L).hom T S) (-1)
      (literalSuspendFromIdentityCycle21 (algebraMap k (P k I)) T.down)
  let p : (L).Hom Y S 0 := (L).comp (neg_add_cancel (1:ℤ)) v z
  let EX₀ := literalCokerStableHZeroEquiv31 s aAff X S
  let EY₀ := literalCokerStableHZeroEquiv31 s aAff Y S
  let EX₁ := literalCokerStableHOneEquiv31 s aAff X T
  let EY₁ := literalCokerStableHOneEquiv31 s aAff Y T
  have hX (x : (L).Hom X T 1) : EX₁ x = EX₀ ((L).comp (neg_add_cancel (1:ℤ)) v x) := rfl
  have hY : EY₁ z = EY₀ p := rfl
  have hcomp : (L).comp (neg_add_cancel (1:ℤ)) v ((L).comp (add_zero (1:ℤ)) z a) =
      (L).comp (zero_add (0:ℤ)) p a :=
    ((L).reassocH (neg_add_cancel (1:ℤ)) (zero_add (0:ℤ)) (add_zero (1:ℤ))
      (neg_add_cancel (1:ℤ)) v z a).symm
  calc
    _ = EX₀ ((L).comp (neg_add_cancel (1:ℤ)) v ((L).comp (add_zero (1:ℤ)) z a)) := hX _
    _ = EX₀ ((L).comp (zero_add (0:ℤ)) p a) := congrArg EX₀ hcomp
    _ = stableCompAfter31 (literalCokerStableHZeroEquiv31 s aAff X Y a) (EY₀ p) :=
      literalCokerStableHZeroEquiv_comp31 s aAff a p
    _ = _ := congrArg
      (stableCompAfter31 (literalCokerStableHZeroEquiv31 s aAff X Y a)) hY.symm

#print axioms literalCokerStableHZeroEquiv_comp31
#print axioms literalCokerStableHOneEquiv_precompZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
