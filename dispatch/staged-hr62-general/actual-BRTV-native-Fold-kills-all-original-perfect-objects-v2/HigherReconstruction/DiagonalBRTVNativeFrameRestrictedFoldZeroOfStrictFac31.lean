import HigherReconstruction.DiagonalBRTVNativeFibreFreeLiftAug31
import HigherReconstruction.DiagonalBRTVNativeFibreFreeLiftFoldIdentity31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFoldOnKStrict31
import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroTransport31

/-! Read zero on the actual lifted free complex while keeping the
already constructed Fold functor abstract in the transport step. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 CategoryTheory PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev nativeFoldFreeTransportTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => nativeFoldFreeTransportTable31 F

theorem nativeFreeLiftFold_strictObjectIdentZero31 [IsDomain (P k I)] (hF : F ≠ 0)
    {X : BoundedCoh R} (e : NativeBoundedFreeFrames31 X) :
    (ℒ).ident ((actualKoszulCohsStrictFold31 F).obj (nativeFreeLiftProjectiveCohs31 s e hF)).val = 0 :=
  nativeFreeLiftFold_identZero31 s e hF

theorem nativeFrameRestrictedFold_identZero_of_strictFac31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ))
    (η : (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ G ≅ actualKoszulCohsStrictFold31 F)
    [IsDomain (P k I)] (hF : F ≠ 0) {X : BoundedCoh R} (e : NativeBoundedFreeFrames31 X) :
    (ℒ).ident (G.obj ((q31 F).obj (nativeKoszulObj31 s (nativeBoundedFreeFrameComplex31 e)))).val = 0 := by
  let B := nativeFreeLiftProjectiveCohs31 s e hF
  let J := actualKoszulCohsStrictInclusion31 F ⋙ q31 F
  let V := actualKoszulCohsStrictFold31 F
  let j : (J ⋙ G).obj B ≅ V.obj B := η.app B
  let a : J.obj B ≅ (q31 F).obj (nativeKoszulObj31 s (nativeBoundedFreeFrameComplex31 e)) :=
    nativeFreeLiftAugDerivedIso31 s e hF
  exact Table.originalHZero_literal_identZero_iso31 (ℒ) (j.symm ≪≫ G.mapIso a)
    (nativeFreeLiftFold_strictObjectIdentZero31 s hF e)

#print axioms nativeFreeLiftFold_strictObjectIdentZero31
#print axioms nativeFrameRestrictedFold_identZero_of_strictFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
