import HigherReconstruction.DiagonalBRTVLiteralBoundarySignedIncl21
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31
import HigherReconstruction.DiagonalBRTVOriginalLiteralStableClasses31

/-! On the same literal first two Cokers, a stable change of the
first arrow factors through the actual j_Q, not merely through
some projective module. Lift the ordinary arrow exactly, not up
to a reselected stable representative, and use its native
degree -1 homotopy with the original signed odd reduction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
open DiagonalClasses (cls_eq)

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalHeadSignedInclTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalHeadSignedInclTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalClosedCokerClassDifference_factorsThroughSignedIncl21
    (x y : (ℒ).ZMap Q T 0) (hc : Table.degreeZero x = Table.degreeZero y) :
    ∃ d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M,
      s.onLiteralClosedCoker31 x - s.onLiteralClosedCoker31 y =
        d.comp (literalShiftInclR31 s Q.down) := by
  let D := (ℒ).hom Q T
  let z : D.X ((-1:ℤ)+1) := x.val-y.val
  obtain ⟨w,hw⟩ := (DiagonalEnriched.boundary_at (D:=D) (n:=(-1:ℤ)) z).mp ((cls_eq x y).mp hc)
  have e : literalBoundaryCycle31 φ₀ w = x-y := Subtype.ext hw
  refine ⟨literalBoundarySignedFreeLeg21 s w,?_⟩
  rw [← s.onLiteralClosedCoker_sub31 x y,← e]
  exact literalBoundary_factorsThroughSignedIncl21 s w

theorem literalStableCokerHead_factorsThroughSignedIncl21
    (a : (ℒ).ZMap Q T 0) (hnz : Function.Injective (fun x : P k I => F*x))
    (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (hc : ∃ N : Coh R, Module.Projective R N.M ∧
      ∃ (u : (s.entryCok Q.down).M →ₗ[R] N.M) (v : N.M →ₗ[R] (s.entryCok T.down).M),
        g - s.onLiteralClosedCoker31 a = v.comp u) :
    ∃ d : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] (s.entryCok T.down).M,
      g - s.onLiteralClosedCoker31 a = d.comp (literalShiftInclR31 s Q.down) := by
  obtain ⟨b,hb⟩ := s.originalLiteralCoker_lift31 hnz g
  have h : Table.degreeZero b = Table.degreeZero a :=
    (s.originalLiteralStableCoker_class_iff31 b a hnz).mpr (by rw [hb]; exact hc)
  obtain ⟨d,hd⟩ := literalClosedCokerClassDifference_factorsThroughSignedIncl21 s b a h
  rw [hb] at hd
  exact ⟨d,hd⟩

#print axioms literalClosedCokerClassDifference_factorsThroughSignedIncl21
#print axioms literalStableCokerHead_factorsThroughSignedIncl21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
