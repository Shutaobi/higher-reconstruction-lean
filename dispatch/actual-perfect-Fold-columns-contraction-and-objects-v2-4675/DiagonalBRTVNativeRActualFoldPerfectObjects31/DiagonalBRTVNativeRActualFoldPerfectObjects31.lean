import HigherReconstruction.DiagonalBRTVNativeFibreFreeLiftAug31
import HigherReconstruction.DiagonalBRTVNativeFibreFreeLiftFoldIdentity31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFoldOnKStrict31
import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroRetract31
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Algebra.Ring.Basic

/-! The same original H₁ Fold annihilates all native bounded projective
R complexes. We prove it by their strict bounded free retraction and
the actual lifted K complex, not by any assumed triangulated comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 CategoryTheory PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev nativePerfFoldOriginalTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "L" => nativePerfFoldOriginalTable31 F

def nativeRActualBoundedFold31 (a : Affine F) :
    BoundedCoh R ⥤ Table.OriginalHZeroObj31 (L) :=
  (nativeKoszulFunctor31 s ⋙ q31 F) ⋙ actualKoszulCohsDerivedFoldOnK31 a

def nativeRActualDerivedFold31 (a : Affine F) :
    FirstDerived R ⥤ Table.OriginalHZeroObj31 (L) :=
  nativeKoszulDerived31 s ⋙ actualKoszulCohsDerivedFoldOnK31 a

private theorem nativeRActualDerivedFold_onObj31 (a : Affine F) (X : BoundedCoh R) :
    (nativeRActualDerivedFold31 s a).obj ((qAc R).obj X) = (nativeRActualBoundedFold31 s a).obj X :=
  rfl

private theorem nativeRActualBoundedFold_freeFrame31 (a : Affine F) {X : BoundedCoh R}
    (e : NativeBoundedFreeFrames31 X) :
    (L).ident ((nativeRActualBoundedFold31 s a).obj (nativeBoundedFreeFrameComplex31 e)).val = 0 := by
  letI : IsDomain (P k I) := NoZeroDivisors.to_isDomain (P k I)
  have hF : F ≠ 0 := by
    intro h
    have hz : F * (0 : P k I) = F * 1 := by simp only [h,zero_mul]
    exact zero_ne_one (a.nonzerodivisor hz)
  let B := nativeFreeLiftProjectiveCohs31 s e hF
  let H := actualKoszulCohsDerivedFoldOnK31 a
  have j : H.obj ((q31 F).obj (nativeFreeLiftStrictK31 s e hF)) ≅
      (⟨actualCohsFoldLabel31 B⟩ : Table.OriginalHZeroObj31 (L)) :=
    (actualKoszulCohsDerivedFoldOnK_strict31 a).app B
  let u : (⟨actualCohsFoldLabel31 B⟩ : Table.OriginalHZeroObj31 (L)) ≅
      (nativeRActualBoundedFold31 s a).obj (nativeBoundedFreeFrameComplex31 e) :=
    j.symm ≪≫ H.mapIso (nativeFreeLiftAugDerivedIso31 s e hF)
  exact Table.originalHZero_literal_identZero_iso31 (L) u (nativeFreeLiftFold_identZero31 s e hF)

theorem nativeRActualBoundedFold_projective_identZero31 (a : Affine F) {X : BoundedCoh R}
    (hp : NativeBoundedProjective31 X) :
    (L).ident ((nativeRActualBoundedFold31 s a).obj X).val = 0 := by
  let e := nativeBoundedFreeFrames31 X hp
  let B := nativeBoundedFreeFrameComplex31 e
  let i : X ⟶ B := nativeBoundedFreeFrameIn31 e
  let p : B ⟶ X := nativeBoundedFreeFrameOut31 e
  let H := nativeRActualBoundedFold31 s a
  have h : i ≫ p = 𝟙 X := nativeBoundedFreeFrameRetract31 e
  have hH : H.map i ≫ H.map p = 𝟙 (H.obj X) :=
    (H.map_comp i p).symm.trans ((congrArg (fun f : X ⟶ X => H.map f) h).trans (H.map_id X))
  exact Table.originalHZero_literal_identZero_retract31 (L) (H.map i) (H.map p) hH
    (nativeRActualBoundedFold_freeFrame31 s a e)

theorem nativeRActualDerivedFold_perfect_identZero31 (a : Affine F) {X : FirstDerived R}
    (hx : FirstDerivedPerfect31 X) : (L).ident ((nativeRActualDerivedFold31 s a).obj X).val = 0 := by
  obtain ⟨P,hP,⟨u⟩⟩ := hx
  let H := nativeRActualDerivedFold31 s a
  have hm : (L).ident (H.obj ((qAc R).obj P)).val = 0 := by
    change (L).ident ((nativeRActualDerivedFold31 s a).obj ((qAc R).obj P)).val = 0
    rw [nativeRActualDerivedFold_onObj31]
    exact nativeRActualBoundedFold_projective_identZero31 s a hP
  exact Table.originalHZero_literal_identZero_iso31 (L) (H.mapIso u) hm

#print axioms nativeRActualBoundedFold_projective_identZero31
#print axioms nativeRActualDerivedFold_perfect_identZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
