import HigherReconstruction.DiagonalBRTVNativeFibreFreeLiftFoldContraction31
import HigherReconstruction.DiagonalBRTVActualKoszulKFreeFoldLiteral31

/-! The actual corrected Fold contraction gives a degree -1 literal
primitive for the identity of the same projective lifted K complex. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {A : BoundedCoh R} (e : NativeBoundedFreeFrames31 A)
variable [IsDomain (P k I)] (hF : F ≠ 0)
set_option maxRecDepth 4300

def nativeFreeLiftProjectiveCohs31 : actualKoszulFiniteProjectiveObj31 F :=
  ⟨nativeFreeLiftStrictK31 s e hF,fun i =>
    inferInstanceAs (Module.Projective (P k I) ((Fin (e i).rank → P k I) × (Fin (e (i+1)).rank → P k I)))⟩

private abbrev nativeLiftFoldOriginalTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "L" => nativeLiftFoldOriginalTable31 F

variable [Fintype I] in
theorem nativeFreeLiftFold_identZero31 :
    (L).ident (actualCohsFoldLabel31 (nativeFreeLiftProjectiveCohs31 s e hF)) = 0 := by
  let B := nativeFreeLiftProjectiveCohs31 s e hF
  obtain ⟨G,hG⟩ := nativeFreeLiftFold_contract31 s e hF
  obtain ⟨H,hH⟩ := actualCohsFoldLiteral_contract_of_total31 B G hG
  exact Z2.EPAbsolute31.epLiteralIdentityBoundary_HZero31 (L) H hH

#print axioms nativeFreeLiftProjectiveCohs31
#print axioms nativeFreeLiftFold_identZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
