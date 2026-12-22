import HigherReconstruction.DiagonalBRTVTest

/-! The actual native cone inclusion X↦(X,0) and its exactness at
the middle original cohomology. Both directions explicitly use
the original preceding two-coordinate boundary, with no abstract
triangle chosen. -/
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

theorem actualNativeConeInclude_H_exact_succ31 (n : ℤ) (y : DiagonalClasses.H E (n+1)) :
    onH (actualNativeConeInclude31 f) (n+1) y = 0 ↔
      ∃ x, onH f (n+1) x = y := by
  obtain ⟨b,rfl⟩ := (exacts E (n+1)).mkQ_surjective y
  change onH (actualNativeConeInclude31 f) (n+1) (cls E (n+1) b) = 0 ↔
    ∃ x, onH f (n+1) x = cls E (n+1) b
  rw [onH_cls]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (DiagonalEnriched.boundary_at (D:=mappingCone f) (n:=n) _).mp
      ((actualNativeClsZero_iff_boundary31 (n+1)
        (DiagonalClasses.onCycles (actualNativeConeInclude31 f) (n+1) b)).mp h)
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    change E.d n u.1 + f.app (n+1) u.2 = b.val at h₁
    change -(D.d (n+1) u.2)=0 at h₂
    let x : cycles D (n+1) := ⟨u.2,neg_eq_zero.mp h₂⟩
    refine ⟨cls D (n+1) x,?_⟩
    rw [onH_cls]
    apply (cls_eq _ _).mpr
    apply (DiagonalEnriched.boundary_at (D:=E) (n:=n) _).mpr
    refine ⟨-u.1,?_⟩
    change E.d n (-u.1) = f.app (n+1) u.2 - b.val
    rw [map_neg,← h₁]
    abel
  · rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := (exacts D (n+1)).mkQ_surjective x
    change onH f (n+1) (cls D (n+1) a) = cls E (n+1) b at hx
    rw [onH_cls] at hx
    obtain ⟨u,hu⟩ := (DiagonalEnriched.boundary_at (D:=E) (n:=n) _).mp ((cls_eq _ _).mp hx)
    apply (actualNativeClsZero_iff_boundary31 (n+1)
      (DiagonalClasses.onCycles (actualNativeConeInclude31 f) (n+1) b)).mpr
    apply (DiagonalEnriched.boundary_at (D:=mappingCone f) (n:=n) _).mpr
    refine ⟨(-u,a.val),Prod.ext ?_ ?_⟩
    · change E.d n (-u) + f.app (n+1) a.val = b.val
      change E.d n u = f.app (n+1) a.val - b.val at hu
      rw [map_neg,hu]
      abel
    · change -(D.d (n+1) a.val)=0
      rw [show D.d (n+1) a.val = 0 from a.property,neg_zero]

theorem actualNativeConeInclude_H_exact31 (n : ℤ) (y : DiagonalClasses.H E n) :
    onH (actualNativeConeInclude31 f) n y = 0 ↔ ∃ x, onH f n x = y := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, m+1=n := ⟨n-1,by omega⟩
  exact actualNativeConeInclude_H_exact_succ31 f m y

#print axioms actualNativeConeInclude31
#print axioms actualNativeClsZero_iff_boundary31
#print axioms actualNativeConeInclude_H_exact_succ31
#print axioms actualNativeConeInclude_H_exact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
