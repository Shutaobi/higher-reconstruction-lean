import HigherReconstruction.DiagonalBRTVActualKoszulGoodTruncQuasi31
import HigherReconstruction.DiagonalBRTVNativeKRestriction31

/-! The actual R-to-K restriction and lower good truncation agree
on the underlying cochain, including the boundary slot. This is
an isomorphism of real P-complexes, not an assumed abstract
derived comparison or an identification with a new R object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower DiagonalEnriched
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (D : Cochain.{u,u} R)
set_option maxRecDepth 4300

theorem nativeGoodTruncRestrict_mem31 (a i : ℤ) (x : D.X i) :
    (show (restrictNativeCochain31 s D).X i from x) ∈
      nativeGoodTruncIdeal31 (restrictNativeCochain31 s D) a i ↔ x ∈ nativeGoodTruncIdeal31 D a i := by
  by_cases hl : i < a
  · simp only [nativeGoodTruncIdeal31,if_pos hl,Submodule.mem_top]
  by_cases he : i = a
  · simp only [nativeGoodTruncIdeal31,if_neg hl,if_pos he,nativeGoodTruncBoundaries_eq31]
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i=j+1 := ⟨i-1,by omega⟩
    rw [boundary_at,boundary_at]
    rfl
  · simp only [nativeGoodTruncIdeal31,if_neg hl,if_neg he,Submodule.mem_bot]

def nativeGoodTruncRestrictComponent31 (a i : ℤ) :
    (nativeGoodTruncCochain31 (restrictNativeCochain31 s D) a).X i →ₗ[P k I]
      (restrictNativeCochain31 s (nativeGoodTruncCochain31 D a)).X i :=
  (nativeGoodTruncIdeal31 (restrictNativeCochain31 s D) a i).liftQ
    (restrictNativeMap31 s (nativeGoodTruncIdeal31 D a i).mkQ)
    (fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr ((s.nativeGoodTruncRestrict_mem31 D a i x).mp hx))

theorem nativeGoodTruncRestrictComponent_onQuot31 (a i : ℤ) (x : D.X i) :
    s.nativeGoodTruncRestrictComponent31 D a i
      ((nativeGoodTruncProj31 (restrictNativeCochain31 s D) a).app i x) =
      (nativeGoodTruncProj31 D a).app i x := rfl

theorem nativeGoodTruncRestrictComponent_bij31 (a i : ℤ) :
    Function.Bijective (s.nativeGoodTruncRestrictComponent31 D a i) := by
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 (restrictNativeCochain31 s D) a i x
    obtain ⟨y,rfl⟩ := nativeGoodTruncProj_surj31 (restrictNativeCochain31 s D) a i y
    rw [nativeGoodTruncRestrictComponent_onQuot31,nativeGoodTruncRestrictComponent_onQuot31] at h
    apply (Submodule.Quotient.eq _).mpr
    exact (s.nativeGoodTruncRestrict_mem31 D a i (x-y)).mpr ((Submodule.Quotient.eq _).mp h)
  · intro y
    obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 D a i y
    exact ⟨(nativeGoodTruncProj31 (restrictNativeCochain31 s D) a).app i x,rfl⟩

def nativeGoodTruncRestrictChain31 (a : ℤ) :
    Chain (nativeGoodTruncCochain31 (restrictNativeCochain31 s D) a)
      (restrictNativeCochain31 s (nativeGoodTruncCochain31 D a)) where
  app i := s.nativeGoodTruncRestrictComponent31 D a i
  comm i z := by
    obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 (restrictNativeCochain31 s D) a i z
    rfl

#print axioms nativeGoodTruncRestrict_mem31
#print axioms nativeGoodTruncRestrictComponent_onQuot31
#print axioms nativeGoodTruncRestrictComponent_bij31
#print axioms nativeGoodTruncRestrictChain31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
