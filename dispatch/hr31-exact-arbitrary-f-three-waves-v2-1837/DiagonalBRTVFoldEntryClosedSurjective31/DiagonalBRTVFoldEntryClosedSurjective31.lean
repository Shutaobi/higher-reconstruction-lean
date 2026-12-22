import HigherReconstruction.DiagonalBRTVFoldEntryClosedForm31

/-! The actual entry embedding is a degreewise strict isomorphism on
these Hom complexes. In particular any literal closed arrow between
the actual folds lifts to a closed raw arrow, not merely an H⁰ class.
This uses the real replaceAr and matrix chart already in entryMap. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
open PointRecovery PointRecovery.Morita Characteristic.Upper
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {X Y : Probe (P k I) (curvature F)}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
local notation "φ" => algebraMap k (P k I)

theorem foldEntryArrow31_bij (n : ℤ) :
    Function.Bijective (((Z2.entryMap φ F).arrow.f X Y).app n) :=
  (((Z2.chart φ F).e (ULift.up (Z2.fold X)) (ULift.up (Z2.fold Y)) n).bijective).comp
    (Z2.replaceAr X Y n).bijective

theorem foldEntryClosed31_surj
    (z : (Z2.literal φ F).dg.ZMap (ULift.up (Z2.fold X)) (ULift.up (Z2.fold Y)) 0) :
    ∃ f : Ar X Y 0, ∃ hf : (H X Y).d 0 f = 0, foldEntryClosed31 f hf = z := by
  let C := (Z2.entryMap φ F).arrow.f X Y
  obtain ⟨f,hf⟩ := (foldEntryArrow31_bij (X:=X) (Y:=Y) 0).surjective z.val
  have h : (H X Y).d 0 f = 0 := by
    apply (foldEntryArrow31_bij (X:=X) (Y:=Y) ((0:ℤ)+1)).injective
    change C.app ((0:ℤ)+1) ((H X Y).d 0 f) = C.app ((0:ℤ)+1) 0
    have hcf : C.app 0 f = z.val := hf
    have hz : ((Z2.literal φ F).dg.hom
        (ULift.up (Z2.fold X)) (ULift.up (Z2.fold Y))).d 0 (C.app 0 f) = 0 := by
      rw [hcf]
      exact z.property
    calc
      C.app ((0:ℤ)+1) ((H X Y).d 0 f) =
          ((Z2.literal φ F).dg.hom
            (ULift.up (Z2.fold X)) (ULift.up (Z2.fold Y))).d 0 (C.app 0 f) :=
        (C.comm 0 f).symm
      _ = 0 := hz
      _ = C.app ((0:ℤ)+1) 0 := (map_zero _).symm
  exact ⟨f,h,Subtype.ext hf⟩

#print axioms foldEntryArrow31_bij
#print axioms foldEntryClosed31_surj
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
