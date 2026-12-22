import HigherReconstruction.DiagonalBRTVNativeStalkRoofZeroRepresentative31

/-! A numerator from the actual source stalk determines a linear
arrow of the same original modules by the unique cut representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
open DiagonalTower DiagonalEnriched
universe u
variable {R : Type u} [CommRing R]

variable {M N : Coh R} {D : Cochain.{u,u} R}

private theorem actualNativeStalkRoofSource_closed31
    (g : Chain (StalkComplex.single M) D) (x : M.M) : D.d 0 (g.app 0 x) = 0 :=
  (g.comm 0 x).trans (map_zero (g.app (0+1)))

private def actualNativeStalkRoofChosen31
    (g : Chain (StalkComplex.single M) D) (s : Chain (StalkComplex.single N) D)
    (hs : Quasi s) (x : M.M) : N.M :=
  Classical.choose (actualNativeStalkRoofTruncRep_existsUnique31 s hs (g.app 0 x)
    (actualNativeStalkRoofSource_closed31 g x))

private theorem actualNativeStalkRoofChosen_read31
    (g : Chain (StalkComplex.single M) D) (s : Chain (StalkComplex.single N) D)
    (hs : Quasi s) (x : M.M) :
    (nativeGoodTruncProj31 D 0).app 0 (g.app 0 x) =
      (nativeGoodTruncProj31 D 0).app 0 (s.app 0 (actualNativeStalkRoofChosen31 g s hs x)) :=
  (Classical.choose_spec (actualNativeStalkRoofTruncRep_existsUnique31 s hs (g.app 0 x)
    (actualNativeStalkRoofSource_closed31 g x))).1

private theorem actualNativeStalkRoofChosen_eq31
    (g : Chain (StalkComplex.single M) D) (s : Chain (StalkComplex.single N) D)
    (hs : Quasi s) (x : M.M) (y : N.M)
    (hy : (nativeGoodTruncProj31 D 0).app 0 (g.app 0 x) =
      (nativeGoodTruncProj31 D 0).app 0 (s.app 0 y)) :
    y = actualNativeStalkRoofChosen31 g s hs x :=
  (Classical.choose_spec (actualNativeStalkRoofTruncRep_existsUnique31 s hs (g.app 0 x)
    (actualNativeStalkRoofSource_closed31 g x))).2 y hy

def actualNativeStalkRoofLinearLift31
    (g : Chain (StalkComplex.single M) D) (s : Chain (StalkComplex.single N) D)
    (hs : Quasi s) : M.M →ₗ[R] N.M where
  toFun := actualNativeStalkRoofChosen31 g s hs
  map_add' x y := by
    symm
    apply actualNativeStalkRoofChosen_eq31 g s hs (x+y)
    simp only [map_add, actualNativeStalkRoofChosen_read31 g s hs]
  map_smul' r x := by
    change actualNativeStalkRoofChosen31 g s hs (r • x) =
      r • actualNativeStalkRoofChosen31 g s hs x
    symm
    apply actualNativeStalkRoofChosen_eq31 g s hs (r • x)
    simp only [map_smul, actualNativeStalkRoofChosen_read31 g s hs]

theorem actualNativeStalkRoofLinearLift_read31
    (g : Chain (StalkComplex.single M) D) (s : Chain (StalkComplex.single N) D)
    (hs : Quasi s) (x : M.M) :
    (nativeGoodTruncProj31 D 0).app 0 (s.app 0 (actualNativeStalkRoofLinearLift31 g s hs x)) =
      (nativeGoodTruncProj31 D 0).app 0 (g.app 0 x) :=
  (actualNativeStalkRoofChosen_read31 g s hs x).symm

#print axioms actualNativeStalkRoofLinearLift31
#print axioms actualNativeStalkRoofLinearLift_read31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
