import HigherReconstruction.DiagonalBRTVLiteralOddFibreFree31
import HigherReconstruction.DiagonalBRTVOriginalProjectiveStalk31

/-! The actual literal closed cokernel maps give the same class in the
original S whenever their matrix cocycles represent the same class.
This is not a claim that the independent Orlov zigzag maps them to
those classes without its arrow-level normalization. -/

noncomputable section
open scoped BigOperators
universe u v

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita DiagonalEnriched
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
open DiagonalClasses (cls_eq)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

namespace Fibre
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
local notation "φ" => algebraMap k (P k I)
local notation "LT" => (Z2.literal φ F).dg

def literalCokerToOddFibre31 (Q : Z2.Label F) :
    (s.entryCok Q.down).M →ₗ[R] (literalOddFibreCoh31 s Q).M :=
  s.descendMap Q.down.killed (Z2.oddFibre_killed31 Q) (Z2.cokerToOddFibre31 Q)

def literalOddFibreToCoker31 (h : ((LT).hom Q T).X (-1)) :
    (literalOddFibreCoh31 s Q).M →ₗ[R] (s.entryCok T.down).M :=
  s.descendMap (Z2.oddFibre_killed31 Q) T.down.killed (Z2.oddFibreToCoker31 φ h)

theorem onLiteralBoundary_factors31 (h : ((LT).hom Q T).X (-1)) :
    onLiteralClosedCoker31 s (Z2.literalBoundaryCycle31 φ h) =
      (literalOddFibreToCoker31 s h).comp (literalCokerToOddFibre31 s Q) := by
  apply LinearMap.ext
  intro y
  exact congrArg (fun a : Q.down.cok →ₗ[P k I] T.down.cok => a y)
    (Z2.literalBoundary_factors31 φ h)

theorem onLiteralClosedCoker_sub31 (x y : (LT).ZMap Q T 0) :
    onLiteralClosedCoker31 s (x-y) = onLiteralClosedCoker31 s x - onLiteralClosedCoker31 s y := by
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := (LinearMap.range Q.down.d₁).mkQ_surjective v
  change (LinearMap.range T.down.d₁).mkQ (Z2.literalZeroBlock31 φ (x-y).val 0 z) =
    (LinearMap.range T.down.d₁).mkQ (Z2.literalZeroBlock31 φ x.val 0 z) -
      (LinearMap.range T.down.d₁).mkQ (Z2.literalZeroBlock31 φ y.val 0 z)
  rw [← map_sub]
  apply congrArg ((LinearMap.range T.down.d₁).mkQ)
  apply Subtype.ext
  funext i
  change (∑ j, (Z2.raw φ x.val i j - Z2.raw φ y.val i j)*z.val j) =
    (∑ j, Z2.raw φ x.val i j*z.val j) - (∑ j, Z2.raw φ y.val i j*z.val j)
  simp only [sub_mul,Finset.sum_sub_distrib]

#print axioms literalCokerToOddFibre31
#print axioms literalOddFibreToCoker31
#print axioms onLiteralBoundary_factors31
#print axioms onLiteralClosedCoker_sub31
end Fibre

namespace Source.Raw
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
variable {Q T : Z2.Label A.normalized.potential}
local notation "s" => Source.presentation A e
local notation "φ" => algebraMap k (P k I)
local notation "LT" => (ordinary A.normalized.potential).model.dg
local notation "p" => U.singular.coh
include nz

theorem literalBoundary_projection_zero31 (h : ((LT).hom Q T).X (-1)) :
    p.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down)
      (s.onLiteralClosedCoker31 (Z2.literalBoundaryCycle31 φ h)) = 0 := by
  let M := s.literalOddFibreCoh31 Q
  letI : Module.Free R M.M := s.literalOddFibre_free31 Q
  letI : Module.Projective R M.M := inferInstance
  let a : (s.entryCok Q.down).M →ₗ[R] M.M := s.literalCokerToOddFibre31 Q
  let b : M.M →ₗ[R] (s.entryCok T.down).M := s.literalOddFibreToCoker31 h
  have ha : p.fromMap (M:=s.entryCok Q.down) (N:=M) a = 0 :=
    U.singular.model.dg.hzero_to_identZero31 (U.projectiveStalk_ident_zero31 nz M) _
  rw [s.onLiteralBoundary_factors31 (Q:=Q) (T:=T) h]
  change p.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) (b.comp a) = 0
  rw [p.mul (M:=s.entryCok Q.down) (N:=M) (T:=s.entryCok T.down) a b,ha]
  exact U.singular.model.dg.comp_zero_rightH031 _

theorem literalClosed_projection_congr31 (x y : (LT).ZMap Q T 0)
    (h : Table.degreeZero x = Table.degreeZero y) :
    p.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) (s.onLiteralClosedCoker31 x) =
      p.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) (s.onLiteralClosedCoker31 y) := by
  have hb := (cls_eq x y).mp h
  obtain ⟨w,hw⟩ := (boundary_at (D:=(LT).hom Q T) (n:=(-1 : ℤ)) (x.val-y.val)).mp hb
  have he : x-y = Z2.literalBoundaryCycle31 φ w := Subtype.ext hw.symm
  apply sub_eq_zero.mp
  rw [← map_sub,← s.onLiteralClosedCoker_sub31,he]
  exact literalBoundary_projection_zero31 U nz w

#print axioms literalBoundary_projection_zero31
#print axioms literalClosed_projection_congr31
end Source.Raw
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
