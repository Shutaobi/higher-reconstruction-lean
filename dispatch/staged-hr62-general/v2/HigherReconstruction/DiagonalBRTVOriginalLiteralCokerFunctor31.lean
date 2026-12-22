import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerHZero31
import HigherReconstruction.DiagonalBRTVLiteralCokerCompose31

/-! The additive H⁰ cokernel read to U.singular.model. It sends each
literal class to the original projection of its actual cokernel map.
No dg comparison or compatibility with an independently chosen
Orlov arrow transport is asserted here. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
open DiagonalClasses (cls exacts pick cls_pick)
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
variable {Q T W : Z2.Label A.normalized.potential}
local notation "s" => Source.presentation A e
local notation "φ" => algebraMap k (P k I)
local notation "LT" => (ordinary A.normalized.potential).model.dg
local notation "ST" => U.singular.model.dg
local notation "p" => U.singular.coh
local notation "atC" => (fun X : Z2.Label A.normalized.potential => p.atModule (s.entryCok X.down))
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def literalCokerHZero31 (x : (LT).Hom Q T 0) : (ST).Hom (atC Q) (atC T) 0 :=
  p.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down)
    (s.onLiteralClosedCoker31 (pick ((LT).hom Q T) 0 x))

include nz

theorem literalCokerHZero_cls31 (x : (LT).ZMap Q T 0) :
    literalCokerHZero31 U (Table.degreeZero x) =
      p.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) (s.onLiteralClosedCoker31 x) :=
  literalClosed_projection_congr31 U nz _ _ (cls_pick _)

theorem literalCokerHZero_one31 (Q : Z2.Label A.normalized.potential) :
    literalCokerHZero31 U ((LT).ident Q) = (ST).ident (atC Q) := by
  change literalCokerHZero31 U (Table.degreeZero (Z2.literalClosedOne31 φ Q)) = _
  rw [literalCokerHZero_cls31 U nz,s.onLiteralClosedCoker_one31,p.one]

theorem literalCokerHZero_comp31 (y : (LT).Hom T W 0) (x : (LT).Hom Q T 0) :
    literalCokerHZero31 U ((LT).comp (zero_add (0:ℤ)) y x) =
      (ST).comp (zero_add (0:ℤ)) (literalCokerHZero31 U y) (literalCokerHZero31 U x) := by
  obtain ⟨f,rfl⟩ := (exacts ((LT).hom T W) 0).mkQ_surjective y
  obtain ⟨g,rfl⟩ := (exacts ((LT).hom Q T) 0).mkQ_surjective x
  rw [(LT).comp_cls (zero_add (0:ℤ)) f g]
  rw [literalCokerHZero_cls31 U nz,literalCokerHZero_cls31 U nz,literalCokerHZero_cls31 U nz]
  rw [s.onLiteralClosedCoker_comp31,p.mul]

theorem literalCokerHZero_sub31 (x y : (LT).Hom Q T 0) :
    literalCokerHZero31 U (x-y) = literalCokerHZero31 U x-literalCokerHZero31 U y := by
  obtain ⟨f,rfl⟩ := (exacts ((LT).hom Q T) 0).mkQ_surjective x
  obtain ⟨g,rfl⟩ := (exacts ((LT).hom Q T) 0).mkQ_surjective y
  rw [← map_sub (cls ((LT).hom Q T) 0) f g]
  rw [literalCokerHZero_cls31 U nz,literalCokerHZero_cls31 U nz,literalCokerHZero_cls31 U nz]
  rw [s.onLiteralClosedCoker_sub31,map_sub]

theorem literalCokerHZero_zero31 :
    literalCokerHZero31 U (0 : (LT).Hom Q T 0) = 0 := by
  simpa only [sub_self] using literalCokerHZero_sub31 U nz (0 : (LT).Hom Q T 0) 0

theorem literalCokerHZero_add31 (x y : (LT).Hom Q T 0) :
    literalCokerHZero31 U (x+y) = literalCokerHZero31 U x+literalCokerHZero31 U y := by
  have h := literalCokerHZero_sub31 U nz (x+y) y
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

#print axioms literalCokerHZero31
#print axioms literalCokerHZero_cls31
#print axioms literalCokerHZero_one31
#print axioms literalCokerHZero_comp31
#print axioms literalCokerHZero_sub31
#print axioms literalCokerHZero_zero31
#print axioms literalCokerHZero_add31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
