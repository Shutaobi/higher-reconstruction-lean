import HigherReconstruction.DiagonalBRTVGraded
import HigherReconstruction.DiagonalBRTVOriginalLiteralStableClasses31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31
import HigherReconstruction.DiagonalBRTVLiteralCokerCompose31

/-! The degree-zero summand operation in the exact original literal
table is the stable R-retraction of the same two literal Cokers.
The ordinary linear arrows are obtained from and are lifted back to
the actual closed matrices. This does not assert the nonzero-degree
shift comparison, triangulated Coker transport, or a thick order. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (exacts)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

private abbrev literalGrSplitZeroTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalGrSplitZeroTable21 F

theorem literalClosedCokerRetract_iff21
    (i : (ℒ).ZMap Q T 0) (p : (ℒ).ZMap T Q 0)
    (hnz : Function.Injective (fun a : P k I => F*a)) :
    (ℒ).comp (zero_add (0:ℤ)) (Table.degreeZero p) (Table.degreeZero i) = (ℒ).ident Q ↔
      ∃ N : Coh R, Module.Projective R N.M ∧
        ∃ (a : (s.entryCok Q.down).M →ₗ[R] N.M)
          (b : N.M →ₗ[R] (s.entryCok Q.down).M),
          (s.onLiteralClosedCoker31 p).comp (s.onLiteralClosedCoker31 i) - LinearMap.id = b.comp a := by
  let z := (ℒ).zcomp (zero_add (0:ℤ)) p i
  let o := Z2.literalClosedOne31 (algebraMap k (P k I)) Q
  have hz : (ℒ).comp (zero_add (0:ℤ)) (Table.degreeZero p) (Table.degreeZero i) =
      Table.degreeZero z :=
    (ℒ).comp_cls (zero_add (0:ℤ)) p i
  have ho : Table.degreeZero o = (ℒ).ident Q := rfl
  have hc : s.onLiteralClosedCoker31 z =
      (s.onLiteralClosedCoker31 p).comp (s.onLiteralClosedCoker31 i) :=
    s.onLiteralClosedCoker_comp31 p i
  have hu : s.onLiteralClosedCoker31 o = LinearMap.id := s.onLiteralClosedCoker_one31 Q
  have h := s.originalLiteralStableCoker_class_iff31 z o hnz
  rw [hc,hu] at h
  exact (Iff.intro (fun e => hz.symm.trans (e.trans ho.symm))
    (fun e => hz.trans (e.trans ho))).trans h

theorem literalGrSplit_zero_iff_actualCokerRetract21
    (hnz : Function.Injective (fun a : P k I => F*a)) :
    (ℒ).GrSplit Q T 0 ↔
      ∃ (i : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
        (p : (s.entryCok T.down).M →ₗ[R] (s.entryCok Q.down).M)
        (N : Coh R), Module.Projective R N.M ∧
          ∃ (a : (s.entryCok Q.down).M →ₗ[R] N.M)
            (b : N.M →ₗ[R] (s.entryCok Q.down).M),
            p.comp i - LinearMap.id = b.comp a := by
  change (∃ (i : (ℒ).Hom Q T 0) (p : (ℒ).Hom T Q 0),
      (ℒ).comp (zero_add (0:ℤ)) p i = (ℒ).ident Q) ↔ _
  constructor
  · rintro ⟨i,p,h⟩
    obtain ⟨x,hx₀⟩ := (exacts ((ℒ).hom Q T) 0).mkQ_surjective i
    obtain ⟨y,hy₀⟩ := (exacts ((ℒ).hom T Q) 0).mkQ_surjective p
    have hx : Table.degreeZero x = i := hx₀
    have hy : Table.degreeZero y = p := hy₀
    have e : (ℒ).comp (zero_add (0:ℤ)) (Table.degreeZero y) (Table.degreeZero x) =
        (ℒ).ident Q := by
      rw [hy,hx]
      exact h
    obtain ⟨N,hN,a,b,hab⟩ := (s.literalClosedCokerRetract_iff21 x y hnz).mp e
    exact ⟨s.onLiteralClosedCoker31 x,s.onLiteralClosedCoker31 y,N,hN,a,b,hab⟩
  · rintro ⟨i,p,N,hN,a,b,hab⟩
    obtain ⟨x,hx⟩ := s.originalLiteralCoker_lift31 hnz i
    obtain ⟨y,hy⟩ := s.originalLiteralCoker_lift31 hnz p
    refine ⟨Table.degreeZero x,Table.degreeZero y,(s.literalClosedCokerRetract_iff21 x y hnz).mpr ?_⟩
    refine ⟨N,hN,a,b,?_⟩
    rw [hy,hx]
    exact hab

#print axioms literalClosedCokerRetract_iff21
#print axioms literalGrSplit_zero_iff_actualCokerRetract21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
