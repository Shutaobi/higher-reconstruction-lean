import HigherReconstruction.DiagonalBRTVNativeConeProjectionH31
import HigherReconstruction.DiagonalBRTVNativeConeIncludeExact31

/-! Exactness of the actual cone projection at the original cone
and shifted source cohomologies, by explicit preceding-degree
matrix (first and second component) witnesses. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTriangle DiagonalTower
open DiagonalClasses (cycles cls cls_eq exacts onH onH_cls)
universe u v
variable {k : Type u} [Field k] {D E : Cochain.{u,v} k} (f : Chain D E)

theorem actualNativeConeMiddleExact_succ31 (n : ℤ)
    (x : DiagonalClasses.H (mappingCone f) (n+1)) :
    actualNativeConeProjectionH31 f (n+1) x = 0 ↔
      ∃ y, onH (actualNativeConeInclude31 f) (n+1) y = x := by
  obtain ⟨z,rfl⟩ := (exacts (mappingCone f) (n+1)).mkQ_surjective x
  change actualNativeConeProjectionH31 f (n+1) (cls (mappingCone f) (n+1) z) = 0 ↔
      ∃ y, onH (actualNativeConeInclude31 f) (n+1) y = cls (mappingCone f) (n+1) z
  rw [actualNativeConeProjectionH_cls31]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (DiagonalEnriched.boundary_at (D:=D) (n:=n+1) _).mp
      ((actualNativeClsZero_iff_boundary31 (n+1+1) (actualNativeConeSecondCycle31 f z)).mp h)
    change D.d (n+1) w = z.val.2 at hw
    have hz := congrArg Prod.fst z.property
    change E.d (n+1) z.val.1 + f.app (n+1+1) z.val.2 = 0 at hz
    let y : cycles E (n+1) := ⟨z.val.1+f.app (n+1) w,by
      change E.d (n+1) (z.val.1+f.app (n+1) w) = 0
      rw [map_add,f.comm,hw,hz]⟩
    refine ⟨cls E (n+1) y,?_⟩
    rw [onH_cls]
    apply (cls_eq _ _).mpr
    apply (DiagonalEnriched.boundary_at (D:=mappingCone f) (n:=n) _).mpr
    refine ⟨(0,w),Prod.ext ?_ ?_⟩
    · change E.d n 0 + f.app (n+1) w = (z.val.1+f.app (n+1) w)-z.val.1
      rw [map_zero,zero_add,add_sub_cancel_left]
    · change -(D.d (n+1) w) = (0 : D.X (n+1+1))-z.val.2
      rw [hw,zero_sub]
  · rintro ⟨y,hy⟩
    obtain ⟨a,rfl⟩ := (exacts E (n+1)).mkQ_surjective y
    change onH (actualNativeConeInclude31 f) (n+1) (cls E (n+1) a) = cls (mappingCone f) (n+1) z at hy
    rw [onH_cls] at hy
    have h := actualNativeConeSecondCycle_clsCongr31 f (n+1) _ _ hy.symm
    have hzero : actualNativeConeSecondCycle31 f (DiagonalClasses.onCycles (actualNativeConeInclude31 f) (n+1) a) = 0 :=
      Subtype.ext rfl
    exact h.trans ((congrArg (cls D (n+1+1)) hzero).trans (map_zero _))

theorem actualNativeConeMiddleExact31 (n : ℤ) (x : DiagonalClasses.H (mappingCone f) n) :
    actualNativeConeProjectionH31 f n x = 0 ↔ ∃ y, onH (actualNativeConeInclude31 f) n y = x := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, m+1=n := ⟨n-1,by omega⟩
  exact actualNativeConeMiddleExact_succ31 f m x

theorem actualNativeConeTailExact31 (n : ℤ) (y : DiagonalClasses.H D (n+1)) :
    onH f (n+1) y = 0 ↔ ∃ x, actualNativeConeProjectionH31 f n x = y := by
  obtain ⟨a,rfl⟩ := (exacts D (n+1)).mkQ_surjective y
  change onH f (n+1) (cls D (n+1) a) = 0 ↔ ∃ x, actualNativeConeProjectionH31 f n x = cls D (n+1) a
  rw [onH_cls]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (DiagonalEnriched.boundary_at (D:=E) (n:=n) _).mp
      ((actualNativeClsZero_iff_boundary31 (n+1) (DiagonalClasses.onCycles f (n+1) a)).mp h)
    let z : cycles (mappingCone f) n := ⟨(-w,a.val),by
      apply Prod.ext
      · change E.d n (-w) + f.app (n+1) a.val = 0
        rw [map_neg,hw,neg_add_cancel]
      · change -(D.d (n+1) a.val) = 0
        rw [show D.d (n+1) a.val = 0 from a.property,neg_zero]⟩
    refine ⟨cls (mappingCone f) n z,(actualNativeConeProjectionH_cls31 f n z).trans ?_⟩
    exact congrArg (cls D (n+1)) (Subtype.ext rfl)
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := (exacts (mappingCone f) n).mkQ_surjective x
    change actualNativeConeProjectionH31 f n (cls (mappingCone f) n z) = cls D (n+1) a at hx
    rw [actualNativeConeProjectionH_cls31] at hx
    have hmap := congrArg (onH f (n+1)) hx.symm
    rw [onH_cls,onH_cls] at hmap
    refine hmap.trans ((actualNativeClsZero_iff_boundary31 (n+1)
      (DiagonalClasses.onCycles f (n+1) (actualNativeConeSecondCycle31 f z))).mpr ?_)
    apply (DiagonalEnriched.boundary_at (D:=E) (n:=n) _).mpr
    refine ⟨-z.val.1,?_⟩
    change E.d n (-z.val.1) = f.app (n+1) z.val.2
    have h := congrArg Prod.fst z.property
    change E.d n z.val.1 + f.app (n+1) z.val.2 = 0 at h
    rw [map_neg]
    calc
      -E.d n z.val.1 = -E.d n z.val.1 + (E.d n z.val.1 + f.app (n+1) z.val.2) := by
        rw [h,add_zero]
      _ = f.app (n+1) z.val.2 := by abel

#print axioms actualNativeConeMiddleExact_succ31
#print axioms actualNativeConeMiddleExact31
#print axioms actualNativeConeTailExact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
