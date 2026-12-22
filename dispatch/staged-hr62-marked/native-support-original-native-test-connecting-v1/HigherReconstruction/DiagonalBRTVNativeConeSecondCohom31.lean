import HigherReconstruction.DiagonalBRTVTest

/-! The true native mapping-cone projection to the shifted source
cycles. A boundary goes to minus the native source boundary. This
is the exact connecting-class coordinate, not a chosen triangle
predicate or a degree-zero reconstruction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTriangle DiagonalTower
open DiagonalClasses (cycles cls cls_eq)
universe u v
variable {k : Type u} [Field k] {D E : Cochain.{u,v} k} (f : Chain D E)

def actualNativeConeSecondCycle31 {n : ℤ} (x : cycles (mappingCone f) n) :
    cycles D (n+1) := by
  refine ⟨x.val.2,?_⟩
  have h := congrArg Prod.snd x.property
  change -(D.d (n+1) x.val.2) = 0 at h
  exact neg_eq_zero.mp h

theorem actualNativeConeSecondCycle_clsCongr_succ31 (n : ℤ)
    (x y : cycles (mappingCone f) (n+1))
    (h : cls (mappingCone f) (n+1) x = cls (mappingCone f) (n+1) y) :
    cls D (n+1+1) (actualNativeConeSecondCycle31 f x) =
      cls D (n+1+1) (actualNativeConeSecondCycle31 f y) := by
  obtain ⟨w,hw⟩ := (DiagonalEnriched.boundary_at (D:=mappingCone f) (n:=n)
    (x.val-y.val)).mp ((cls_eq x y).mp h)
  have h' := congrArg Prod.snd hw
  change -(D.d (n+1) w.2) = x.val.2 - y.val.2 at h'
  apply (cls_eq _ _).mpr
  apply (DiagonalEnriched.boundary_at (D:=D) (n:=n+1) _).mpr
  exact ⟨-w.2,(map_neg (D.d (n+1)) w.2).trans h'⟩

theorem actualNativeConeSecondCycle_clsCongr31 (n : ℤ)
    (x y : cycles (mappingCone f) n)
    (h : cls (mappingCone f) n x = cls (mappingCone f) n y) :
    cls D (n+1) (actualNativeConeSecondCycle31 f x) =
      cls D (n+1) (actualNativeConeSecondCycle31 f y) := by
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, j+1=n := ⟨n-1,by omega⟩
  exact actualNativeConeSecondCycle_clsCongr_succ31 f j x y h

#print axioms actualNativeConeSecondCycle31
#print axioms actualNativeConeSecondCycle_clsCongr31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
