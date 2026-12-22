import HigherReconstruction.DiagonalBRTVNativeTestConeRightDiff21
import HigherReconstruction.DiagonalBRTVNativeTestConeRightRawAssoc31

/-! Read the already checked signed rule on the original right action.
Both are literal formulas with the same two mappingCone coordinates. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
open DiagonalWeights (twist)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z U V : S}

abbrev nativeTestConeDual21 (t : L.Test X Y Z) (A : S) := mappingCone (L.post A t.f)

theorem actualNativeTestConeRightRaw_zeroLeft21 (t : L.Test X Y Z)
    {p q n : ℤ} (e : p+q=n) (g : (L.hom U V).X q) :
    actualNativeTestConeRightRaw31 t e (0 : (nativeTestConeDual21 t V).X p) g = 0 := by
  apply Prod.ext
  · change L.m e 0 g = 0
    rw [map_zero, LinearMap.zero_apply]
  · change L.m (show p+1+q=n+1 by omega) 0 g = 0
    rw [map_zero, LinearMap.zero_apply]

theorem actualNativeTestConeRightRaw_subLeft21 (t : L.Test X Y Z)
    {p q n : ℤ} (e : p+q=n) (a b : (nativeTestConeDual21 t V).X p) (g : (L.hom U V).X q) :
    actualNativeTestConeRightRaw31 t e (a-b) g =
    actualNativeTestConeRightRaw31 t e a g - actualNativeTestConeRightRaw31 t e b g := by
  apply Prod.ext
  · change L.m e (a.1-b.1) g = L.m e a.1 g - L.m e b.1 g
    rw [map_sub, LinearMap.sub_apply]
  · let e' : p+1+q=n+1 := by omega
    change L.m e' (a.2-b.2) g = L.m e' a.2 g - L.m e' b.2 g
    rw [map_sub, LinearMap.sub_apply]

theorem actualNativeTestConeRightRaw_d21 (t : L.Test X Y Z) {p q n : ℤ} (e : p+q=n)
    (x : (nativeTestConeDual21 t V).X p) (g : (L.hom U V).X q) :
    (nativeTestConeDual21 t U).d n (actualNativeTestConeRightRaw31 t e x g) =
      actualNativeTestConeRightRaw31 t (show p+1+q=n+1 by omega) ((nativeTestConeDual21 t V).d p x) g +
      twist p (actualNativeTestConeRightRaw31 t (show p+(q+1)=n+1 by omega) x ((L.hom U V).d q g)) :=
  Table.nativeTestConeRight_d21 t e x g

theorem actualNativeTestConeRightRaw_d_closedRight21 (t : L.Test X Y Z)
    {p q n : ℤ} (e : p+q=n) (x : (nativeTestConeDual21 t V).X p) (g : L.ZMap U V q) :
    (nativeTestConeDual21 t U).d n (actualNativeTestConeRightRaw31 t e x g.val) =
      actualNativeTestConeRightRaw31 t (show p+1+q=n+1 by omega)
        ((nativeTestConeDual21 t V).d p x) g.val := by
  rw [actualNativeTestConeRightRaw_d21 t e x g.val,
    show (L.hom U V).d q g.val = 0 from g.property,actualNativeTestConeRightRaw_zero31]
  simp [twist]

#print axioms actualNativeTestConeRightRaw_zeroLeft21
#print axioms actualNativeTestConeRightRaw_subLeft21
#print axioms actualNativeTestConeRightRaw_d21
#print axioms actualNativeTestConeRightRaw_d_closedRight21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
