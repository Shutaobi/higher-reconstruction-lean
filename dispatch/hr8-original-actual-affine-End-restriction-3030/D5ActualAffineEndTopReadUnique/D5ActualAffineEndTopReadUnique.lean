import D5ActualCechZeroOriginalEntry

/-! On a genuine affine open of the same sheaf T, the End action
on its top sections determines the action on each subopen. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

theorem NativeOriginalAtlasOverlapData.localEnd_agreeAt_of_top
    {X : Scheme.{u}} {T : X.Modules} {W : X.Opens}
    (D : NativeOriginalAtlasOverlapData T W W)
    (P Q : AtlasLocalEnd T W)
    (top : P.on W le_rfl = Q.on W le_rfl) (V : X.Opens) (hV : V ≤ W) :
    P.on V hV = Q.on V hV := by
  have atEqual (Z : X.Opens) (e : Z = W) (hZ : Z ≤ W) :
      P.on Z hZ = Q.on Z hZ := by
    subst Z
    exact top
  have atMeet : P.on (W ⊓ W) inf_le_left = Q.on (W ⊓ W) inf_le_right :=
    atEqual (W ⊓ W) (inf_idem W) inf_le_left
  exact D.agreeFromTop P Q atMeet V hV hV

#print axioms NativeOriginalAtlasOverlapData.localEnd_agreeAt_of_top
end HigherReconstruction.D5ActualAffine
end
