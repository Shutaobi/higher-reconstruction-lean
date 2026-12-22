import HigherReconstruction.DiagonalBRTVNativeTestConeRightRaw31

/-! Literal original cone generators. The lower generator has
degree minus one; its actual differential is the upper generator
composed with the original f, and its evaluation is the given h. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z : S} (c : L.Test X Y Z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def actualNativeTestConeYGen31 : (mappingCone (Table.post Y c.f)).X 0 :=
  (L.id Y,0)

def actualNativeTestConeXGen31 : (mappingCone (Table.post X c.f)).X (-1) :=
  (0,cast (congrArg (L.hom X X).X (show (0:ℤ)=-1+1 by decide)) (L.id X))

theorem actualNativeTestConeYGen_d31 :
    (mappingCone (Table.post Y c.f)).d 0 (actualNativeTestConeYGen31 c) = 0 := by
  change ((L.hom Y Y).d 0 (L.id Y) + L.m (zero_add (0+1)) c.f.val 0,
    -(L.hom Y X).d (0+1) 0) = (0,0)
  rw [L.closed,map_zero,zero_add,map_zero,neg_zero]
  exact Prod.ext (zero_add _) rfl

theorem actualNativeTestConeXGen_d31 :
    (mappingCone (Table.post X c.f)).d (-1) (actualNativeTestConeXGen31 c) =
      actualNativeTestConeRightRaw31 c (zero_add 0) (actualNativeTestConeYGen31 c) c.f.val := by
  apply Prod.ext
  · have h : ((mappingCone (Table.post X c.f)).d (-1) (actualNativeTestConeXGen31 c)).1 = c.f.val := by
      let e : (0 : ℤ)=(-1)+1 := by decide
      let v := cast (congrArg (L.hom X X).X e) (L.id X)
      calc
        _ = (L.hom X Y).d (-1) 0 + L.m (zero_add ((-1:ℤ)+1)) c.f.val v := rfl
        _ = L.m (zero_add ((-1:ℤ)+1)) c.f.val v := by rw [map_zero,zero_add]
        _ = _ := (L.unit c.f.val).2
    exact h.trans (L.unit c.f.val).1.symm
  · have h : ((mappingCone (Table.post X c.f)).d (-1) (actualNativeTestConeXGen31 c)).2 = 0 := by
      change -(L.hom X X).d 0 (L.id X) = 0
      rw [L.closed,neg_zero]
    refine h.trans ?_
    symm
    change L.m (show (0+1:ℤ)+0=0+1 by decide) (0 : (L.hom Y X).X (0+1)) c.f.val = 0
    rw [map_zero,LinearMap.zero_apply]

theorem actualNativeTestConeYGen_eval31 :
    (c.check Y).app 0 (actualNativeTestConeYGen31 c) = c.i.val := by
  change L.m (zero_add 0) c.i.val (L.id Y) +
    L.m (show (-1:ℤ)+(0+1)=0 by decide) c.h 0 = c.i.val
  rw [map_zero,add_zero,(L.unit c.i.val).2]

theorem actualNativeTestConeXGen_eval31 :
    (c.check X).app (-1) (actualNativeTestConeXGen31 c) = c.h := by
  change L.m (zero_add (-1)) c.i.val 0 + L.m (add_zero (-1)) c.h (L.id X) = c.h
  rw [map_zero,zero_add,(L.unit c.h).2]

#print axioms actualNativeTestConeYGen_d31
#print axioms actualNativeTestConeXGen_d31
#print axioms actualNativeTestConeYGen_eval31
#print axioms actualNativeTestConeXGen_eval31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
