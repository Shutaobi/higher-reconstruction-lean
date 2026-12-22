import HigherReconstruction.DiagonalBRTVMappingConeQuasiBoundary31
import HigherReconstruction.DiagonalBRTVTargetUnitPrimitiveChoice31
import HigherReconstruction.DiagonalBRTVMarkedSplitCone31
import HigherReconstruction.DiagonalBRTVIdentity

/-!
At a contractible label the zero second arrow and zero homotopy
give a represented cone on any specified closed arrow with
invertible class. If the target of the first arrow is nonzero in
H⁰, this particular represented test has no strong cone matrix.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cycles cls pick cls_pick)
open DiagonalTriangle (mappingCone_boundary_of_quasi31)
open DiagonalTower (Quasi)
universe u v w
variable {k : Type u} [Field k] {O : Type w} {L : Table.{u,v,w} k O}
variable {X Y : O} (f : L.ZMap X Y 0) (Z : O)

def zeroEndpointConeTest31 : L.Test X Y Z where
  f := f
  i := 0
  h := 0
  dh := by
    change (L.hom X Z).d (-1) 0 = L.m (zero_add (0:ℤ)) 0 f.val
    rw [map_zero,map_zero,LinearMap.zero_apply]

theorem zeroEndpointConeTest_represents31 (hf : L.Invertible (degreeZero f))
    (ε : (L.hom Z Z).X (-1)) (hε : (L.hom Z Z).d (-1) ε = L.id Z) :
    (zeroEndpointConeTest31 f Z).represents := by
  obtain ⟨g,hgf,hfg⟩ := hf
  let m : L.Match X Y := ⟨f,pick _ _ g,
    by simpa only [degreeZero,cls_pick] using hgf,
    by simpa only [degreeZero,cls_pick] using hfg⟩
  intro W
  let c := zeroEndpointConeTest31 f Z
  change Quasi (c.check W)
  have hq : Quasi (post W c.f) := m.post_quasi W
  constructor
  · intro n y hy
    let z := L.m (a:=W) (b:=Z) (c:=Z) (show (-1:ℤ)+(n+1)=n by omega) ε y
    refine ⟨0,map_zero _,z,?_⟩
    rw [map_zero,zero_add]
    exact targetUnitPrimitive_left_boundary31 L ε hε n y hy
  · intro n x hx _
    exact mappingCone_boundary_of_quasi31 (post W c.f) hq n x hx

theorem zeroEndpointConeTest_noSplit31 (hY : L.ident Y ≠ 0) :
    ¬ Nonempty (SplitConeMatrix31 (zeroEndpointConeTest31 f Z)) := by
  rintro ⟨d⟩
  have he := d.pi
  change L.m (zero_add (0:ℤ)) d.p 0 = L.id Y at he
  rw [map_zero] at he
  apply hY
  let z : cycles (L.hom Y Y) 0 := ⟨L.id Y,L.closed Y⟩
  have hz : z = 0 := Subtype.ext he.symm
  change cls (L.hom Y Y) 0 z = 0
  rw [hz,map_zero]

#print axioms zeroEndpointConeTest_represents31
#print axioms zeroEndpointConeTest_noSplit31
end HigherReconstruction.PointRecovery.Morita.Table
end
