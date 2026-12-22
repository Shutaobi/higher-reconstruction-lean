import HigherReconstruction.DiagonalBRTVLiteralCokerStableHOneEquiv31
import HigherReconstruction.DiagonalBRTVLiteralDoubleSuspendCokerR21
import HigherReconstruction.DiagonalBRTVStableCrossHomComposition31

/-! The original degree-two read uses the two literal signed
suspensions, not a parity identification with an unsigned H^0.
The composite positive marker reads as the identity on the actual
double-suspension Coker. Its periodic read uses the original
same-ring Coker equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open DiagonalClasses (cls)
open _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through
universe u
variable {k I : Type u} [Field k] {F : P k I}
private abbrev literalCokerHTwoTable31 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "L" => literalCokerHTwoTable31 F
local notation "φ₀" => (algebraMap k (P k I))
private abbrev literalCokerHTwoShiftLabel31 (T : Z2.Label F) : Z2.Label F :=
  ULift.up (Factor.literalSuspendFactor31 T.down)
local notation "Sg" => literalCokerHTwoShiftLabel31
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private def literalCokerHTwoPositiveOne31 (T : Z2.Label F) : (L).Hom (Sg T) T 1 :=
  cls ((L).hom (Sg T) T) 1 (literalSuspendToIdentityCycle21 φ₀ T.down)

private def literalCokerHTwoNegativeOne31 (T : Z2.Label F) : (L).Hom T (Sg T) (-1) :=
  cls ((L).hom T (Sg T)) (-1) (literalSuspendFromIdentityCycle21 φ₀ T.down)

def literalCokerHTwoPositiveMarker31 (T : Z2.Label F) : (L).Hom (Sg (Sg T)) T 2 :=
  (L).comp (show (1:ℤ)+1=2 by decide) (literalCokerHTwoPositiveOne31 T)
    (literalCokerHTwoPositiveOne31 (Sg T))

variable {R : Type u} [CommRing R] [Algebra k R] [Fintype I] [IsLocalRing R] (s : Fibre k R F)

def literalCokerStableHTwoRead31 (aAff : Affine F) (X T : Z2.Label F) (z : (L).Hom X T 2) :
    StableHom R (s.entryCok X.down).M (s.entryCok (Sg (Sg T)).down).M :=
  literalCokerStableHOneEquiv31 s aAff X (Sg T)
    ((L).comp (show (-1:ℤ)+2=1 by decide) (literalCokerHTwoNegativeOne31 T) z)

theorem literalCokerStableHTwoRead_positiveMarker31 (aAff : Affine F) (T : Z2.Label F) :
    literalCokerStableHTwoRead31 s aAff (Sg (Sg T)) T (literalCokerHTwoPositiveMarker31 T) =
      (nulls R (s.entryCok (Sg (Sg T)).down).M (s.entryCok (Sg (Sg T)).down).M).mkQ LinearMap.id := by
  let S := Sg T
  let SS := Sg S
  let u := literalCokerHTwoPositiveOne31 T
  let w := literalCokerHTwoPositiveOne31 S
  let v := literalCokerHTwoNegativeOne31 T
  let E := literalCokerStableHOneEquiv31 s aAff SS S
  have h₀ : (L).comp (neg_add_cancel (1:ℤ)) v u = (L).ident S :=
    ((L).comp_cls (neg_add_cancel (1:ℤ)) (literalSuspendFromIdentityCycle21 φ₀ T.down)
      (literalSuspendToIdentityCycle21 φ₀ T.down)).trans
      (congrArg (fun q : (L).ZMap S S 0 => cls ((L).hom S S) 0 q)
        (literalSuspendIdentityCompAtSuspended21 φ₀ T.down))
  have h₁ : (L).comp (show (-1:ℤ)+2=1 by decide) v
      ((L).comp (show (1:ℤ)+1=2 by decide) u w) = w := calc
    _ = (L).comp (zero_add (1:ℤ)) ((L).comp (neg_add_cancel (1:ℤ)) v u) w :=
      ((L).reassocH (neg_add_cancel (1:ℤ)) (zero_add (1:ℤ)) (show (1:ℤ)+1=2 by decide)
        (show (-1:ℤ)+2=1 by decide) v u w).symm
    _ = (L).comp (zero_add (1:ℤ)) ((L).ident S) w :=
      congrArg (fun q : (L).Hom S S 0 => (L).comp (zero_add (1:ℤ)) q w) h₀
    _ = _ := ((L).unitH w).1
  calc
    _ = E ((L).comp (show (-1:ℤ)+2=1 by decide) v
        ((L).comp (show (1:ℤ)+1=2 by decide) u w)) := rfl
    _ = E w := congrArg E h₁
    _ = _ := literalCokerStableHOneEquiv_positiveMarker31 s aAff S

theorem literalCokerStableHTwoRead_positiveMarker_period31 (aAff : Affine F) (T : Z2.Label F) :
    let SS := Sg (Sg T)
    let e := literalDoubleSuspendCokerR21 s T.down
    let e₀ := (nulls R (s.entryCok SS.down).M (s.entryCok T.down).M).mkQ e.toLinearMap
    stableCompAfter31 (literalCokerStableHTwoRead31 s aAff SS T (literalCokerHTwoPositiveMarker31 T))
      e₀ = e₀ := by
  let SS := Sg (Sg T)
  let e := literalDoubleSuspendCokerR21 s T.down
  let e₀ := (nulls R (s.entryCok SS.down).M (s.entryCok T.down).M).mkQ e.toLinearMap
  change stableCompAfter31
      (literalCokerStableHTwoRead31 s aAff SS T (literalCokerHTwoPositiveMarker31 T)) e₀ = e₀
  calc
    _ = stableCompAfter31
        ((nulls R (s.entryCok SS.down).M (s.entryCok SS.down).M).mkQ LinearMap.id) e₀ :=
      congrArg (fun q => stableCompAfter31 q e₀)
        (literalCokerStableHTwoRead_positiveMarker31 s aAff T)
    _ = _ := stableCompAfter_id_comp31 e₀

#print axioms literalCokerStableHTwoRead31
#print axioms literalCokerStableHTwoRead_positiveMarker31
#print axioms literalCokerStableHTwoRead_positiveMarker_period31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
