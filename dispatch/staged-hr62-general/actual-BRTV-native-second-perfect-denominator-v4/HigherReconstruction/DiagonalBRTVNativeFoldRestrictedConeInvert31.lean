import HigherReconstruction.DiagonalBRTVNativeFoldProjectiveLiftConeZero31
import HigherReconstruction.DiagonalBRTVNativeKoszulRestrictedResolvedConeDerivedIso31

/-! Use the actual resolved cone test on the exact original R arrow.
No artificial replacement of its cone, labels or chosen quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev restrictedRconeFoldTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => restrictedRconeFoldTable31 F

theorem nativeFold_invertsRestrictedArrow_of_restrictedConeIdentZero31
    (G : KoszulBounded31.derived31 F ⥤ Table.OriginalHZeroObj31 (ℒ))
    (η : (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ G ≅ actualKoszulCohsStrictFold31 F)
    (a : Affine F) {A B : BoundedCoh R} (f : A ⟶ B)
    (h : (ℒ).ident (G.obj ((q31 F).obj (nativeKoszulObj31 s (chainCone31 f)))).val = 0) :
    IsIso (G.map ((q31 F).map (nativeKoszulHom31 s f))) := by
  obtain ⟨r⟩ := nativeKoszulProjectiveArrowLift_actual31 a (nativeKoszulHom31 s f)
  exact nativeFold_invertsArrow_of_projectiveConeImageIdentZero31 G η r
    ((q31 F).obj (nativeKoszulObj31 s (chainCone31 f))) (nativeKoszulRestrictedResolvedConeDerivedIso31 s f r) h

#print axioms nativeFold_invertsRestrictedArrow_of_restrictedConeIdentZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
