import HigherReconstruction.DiagonalBRTVActualKoszulTruncBoundedFactor31
import HigherReconstruction.DiagonalBRTVActualKoszulGoodTruncAction31
import HigherReconstruction.DiagonalBRTVActualKoszulGoodTruncQuasi31
import HigherReconstruction.DiagonalBRTVActualKoszulConeTailQuasi31

/-! The same bounded actual K complex, considered as bounded above,
uses the previous strict quotient-factor map. Correctness in the
two rows at and immediately below the cutoff suffices for a true
bounded quasi after lower good truncation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

def nativeKoszulBoundedAsAbove31 (A : KoszulBounded31 F) : NativeKoszulBoundedAbove31 F where
  D := A.base.cochain
  finiteTerm := A.base.finiteTerm
  upper := A.base.upper
  beyond i h := A.base.outside i (.inr h)
  h := A.action.h
  square i x := by
    have h := LinearMap.congr_fun (congrFun A.action.hsq i) x
    rw [compose_eval] at h
    exact h
  homotopy i x := by
    have h := LinearMap.congr_fun (congrFun A.action.dh i) x
    rw [delta_eval] at h
    exact h

theorem nativeKoszulBoundedAsAbove_trunc31 (A : KoszulBounded31 F) (a : ℤ) :
    (nativeKoszulBoundedAsAbove31 A).trunc31 a = actualKoszulGoodTrunc31 A a := rfl

variable {A B : KoszulBounded31 F} (f : A ⟶ B) {a : ℤ} (ha : a ≤ B.base.lower)

def nativeKoszulApproxTruncFactor31 : actualKoszulGoodTrunc31 A a ⟶ B :=
  (nativeKoszulBoundedAsAbove31 A).factorToBounded31 ⟨f.val,f.property⟩ ha

theorem nativeKoszulApproxTruncFactor_read31 (i : ℤ) (x : A.base.cochain.X i) :
    (nativeKoszulApproxTruncFactor31 f ha).val.app i ((actualKoszulGoodTruncProj31 A a).val.app i x) =
      f.val.app i x := rfl

theorem nativeKoszulApproxTruncFactor_quasi31
    (h : ∀ n : ℤ, a-2 ≤ n → NativeKoszulCohZeroAt31 (nativeKoszulCone31 f) n) :
    quasi31 F (nativeKoszulApproxTruncFactor31 f ha) := by
  let p := actualKoszulGoodTruncProj31 A a
  constructor
  · intro n y hy
    by_cases hi : a ≤ n+1
    · obtain ⟨x,hx,w,hw⟩ := nativeKoszulCone_quasiLiftAt31 f n (h n (by omega)) y hy
      refine ⟨p.val.app (n+1) x,?_,w,?_⟩
      · rw [p.val.comm,hx,map_zero]
      · rw [nativeKoszulApproxTruncFactor_read31]
        exact hw
    · have hy0 := B.base.outside_zero (n+1) (.inl (show n+1 < B.base.lower by omega)) y
      refine ⟨0,map_zero _,0,?_⟩
      rw [map_zero,map_zero,zero_add,hy0]
  · rintro j y hy ⟨w,hw⟩
    by_cases hi : a ≤ j+1
    · obtain ⟨x,hx,he⟩ := nativeGoodTruncProj_cycle_lift31 A.base.cochain hi y hy
      have he' : p.val.app (j+1) x = y := he
      have hwd : B.base.cochain.d j w = f.val.app (j+1) x :=
        hw.trans ((congrArg ((nativeKoszulApproxTruncFactor31 f ha).val.app (j+1)) he'.symm).trans
          (nativeKoszulApproxTruncFactor_read31 f ha (j+1) x))
      obtain ⟨n,rfl⟩ : ∃ n : ℤ, j=n+1 := ⟨j-1,by omega⟩
      obtain ⟨u,hu⟩ := nativeKoszulCone_quasiDetectAt31 f n (h n (by omega)) x hx w hwd
      exact ⟨p.val.app (n+1) u,(p.val.comm (n+1) u).trans
        ((congrArg (p.val.app (n+1+1)) hu).trans he')⟩
    · have h₀ : y=0 := @Subsingleton.elim _
        (nativeGoodTruncCochain_below31 A.base.cochain (show j+1<a by omega)) y 0
      exact ⟨0,(map_zero _).trans h₀.symm⟩

#print axioms nativeKoszulBoundedAsAbove_trunc31
#print axioms nativeKoszulApproxTruncFactor_read31
#print axioms nativeKoszulApproxTruncFactor_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
