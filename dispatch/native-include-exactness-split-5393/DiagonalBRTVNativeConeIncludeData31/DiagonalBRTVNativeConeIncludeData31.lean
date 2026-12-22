import HigherReconstruction.DiagonalBRTVTest
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTriangle DiagonalTower
open DiagonalClasses (cycles cls cls_eq exacts onH onH_cls)
universe u v
variable {k : Type u} [Field k] {D E : Cochain.{u,v} k} (f : Chain D E)

def actualNativeConeInclude31 : Chain E (mappingCone f) where
  app n := (LinearMap.id : E.X n →ₗ[k] E.X n).prod 0
  comm n x := by
    change (E.d n x + f.app (n+1) 0,-(D.d (n+1) 0)) = (E.d n x,0)
    rw [map_zero,add_zero,map_zero,neg_zero]

theorem actualNativeClsZero_iff_boundary31 {G : Cochain.{u,v} k}
    (n : ℤ) (x : cycles G n) :
    cls G n x = 0 ↔ x.val ∈ DiagonalEnriched.boundaries G n := by
  have hz : cls G n (0 : cycles G n) = 0 := map_zero _
  calc
    cls G n x = 0 ↔ cls G n x = cls G n (0 : cycles G n) := by rw [hz]
    _ ↔ x.val - (0 : G.X n) ∈ DiagonalEnriched.boundaries G n := cls_eq x 0
    _ ↔ _ := by rw [sub_zero]

theorem actualNativeConeInclude_clsZero31 (n : ℤ) (b : cycles E n) :
    onH (actualNativeConeInclude31 f) n (cls E n b) = 0 ↔
      (b.val,(0 : D.X (n+1))) ∈ DiagonalEnriched.boundaries (mappingCone f) n := by
  rw [onH_cls]
  exact actualNativeClsZero_iff_boundary31 n (DiagonalClasses.onCycles (actualNativeConeInclude31 f) n b)

#print axioms actualNativeConeInclude31
#print axioms actualNativeClsZero_iff_boundary31
#print axioms actualNativeConeInclude_clsZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
