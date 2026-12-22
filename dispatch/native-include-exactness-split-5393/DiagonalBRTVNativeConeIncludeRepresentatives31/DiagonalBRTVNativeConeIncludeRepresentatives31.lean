import HigherReconstruction.DiagonalBRTVTest
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTriangle DiagonalTower
open DiagonalClasses (cycles cls cls_eq exacts onH onH_cls)
universe u v
variable {k : Type u} [Field k] {D E : Cochain.{u,v} k} (f : Chain D E)

/-! Boundary witnesses for the original cone inclusion before any
cohomology quotient: the two original coordinates remain explicit. -/
theorem actualNativeConeInclude_boundaryDetect31 (n : ℤ) (b : cycles E (n+1))
    (h : (b.val,(0 : D.X (n+1+1))) ∈ DiagonalEnriched.boundaries (mappingCone f) (n+1)) :
    ∃ a : cycles D (n+1), f.app (n+1) a.val-b.val ∈ DiagonalEnriched.boundaries E (n+1) := by
  obtain ⟨u,hu⟩ := (DiagonalEnriched.boundary_at (D:=mappingCone f) (n:=n)
    (b.val,(0 : D.X (n+1+1)))).mp h
  have h₁ := congrArg Prod.fst hu
  have h₂ := congrArg Prod.snd hu
  change E.d n u.1 + f.app (n+1) u.2 = b.val at h₁
  change -(D.d (n+1) u.2)=0 at h₂
  refine ⟨⟨u.2,neg_eq_zero.mp h₂⟩,(DiagonalEnriched.boundary_at (D:=E) (n:=n) _).mpr ⟨-u.1,?_⟩⟩
  change E.d n (-u.1) = f.app (n+1) u.2 - b.val
  rw [map_neg,← h₁]
  abel

theorem actualNativeConeInclude_boundaryLift31 (n : ℤ) (a : cycles D (n+1)) (b : cycles E (n+1))
    (h : f.app (n+1) a.val-b.val ∈ DiagonalEnriched.boundaries E (n+1)) :
    (b.val,(0 : D.X (n+1+1))) ∈ DiagonalEnriched.boundaries (mappingCone f) (n+1) := by
  obtain ⟨u,hu⟩ := (DiagonalEnriched.boundary_at (D:=E) (n:=n) _).mp h
  apply (DiagonalEnriched.boundary_at (D:=mappingCone f) (n:=n) _).mpr
  refine ⟨(-u,a.val),Prod.ext ?_ ?_⟩
  · change E.d n (-u) + f.app (n+1) a.val = b.val
    rw [map_neg,hu]
    abel
  · change -(D.d (n+1) a.val)=0
    rw [show D.d (n+1) a.val = 0 from a.property,neg_zero]

#print axioms actualNativeConeInclude_boundaryDetect31
#print axioms actualNativeConeInclude_boundaryLift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
