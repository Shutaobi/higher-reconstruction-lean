import HigherReconstruction.DiagonalBRTVCWBoundedSingularPre
import HigherReconstruction.DiagonalBRTVCWBoundedSingularCofinalBoundary31

/-! Transport eventual finite-stage bijectivity to the actual singular
Yoneda colimit of the same precomposition map. Zero reflection uses
actual later boundaries rather than assuming injective transitions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre

open DiagonalTower (Chain)
open DiagonalClasses (H cls exacts onH onH_cls)
open BoundedSingularHom (cochain ofStage riseChain31 cofinalH31 cofinalH_zero31 cofinalH_advance31)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularPreStage (preChain)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem pre_onH_ofStage31 (f : Chain A.cochain B.cochain) (q : ℤ) (t : ℕ)
    (x : H (stageComplex k B C t) q) :
    onH (preFullChain k (A:=A) (B:=B) (C:=C) f) q (onH (ofStage k B C t) q x) =
      onH (ofStage k A C t) q (onH (preChain k (A:=A) (B:=B) (C:=C) f t) q x) := by
  obtain ⟨a,rfl⟩ := (exacts (stageComplex k B C t) q).mkQ_surjective x
  change onH (preFullChain k (A:=A) (B:=B) (C:=C) f) q
      (onH (ofStage k B C t) q (cls (stageComplex k B C t) q a)) =
    onH (ofStage k A C t) q (onH (preChain k (A:=A) (B:=B) (C:=C) f t) q
      (cls (stageComplex k B C t) q a))
  simp only [onH_cls]
  apply congrArg (cls (cochain k A C) q)
  exact Subtype.ext (pre_j k (A:=A) (B:=B) (C:=C) f q t a.val)

theorem pre_onH_rise31 (f : Chain A.cochain B.cochain) (q : ℤ) {s t : ℕ} (h : s ≤ t)
    (x : H (stageComplex k B C s) q) :
    onH (preChain k (A:=A) (B:=B) (C:=C) f t) q (onH (riseChain31 k B C h) q x) =
      onH (riseChain31 k A C h) q (onH (preChain k (A:=A) (B:=B) (C:=C) f s) q x) := by
  obtain ⟨a,rfl⟩ := (exacts (stageComplex k B C s) q).mkQ_surjective x
  change onH (preChain k (A:=A) (B:=B) (C:=C) f t) q
      (onH (riseChain31 k B C h) q (cls (stageComplex k B C s) q a)) =
    onH (riseChain31 k A C h) q (onH (preChain k (A:=A) (B:=B) (C:=C) f s) q
      (cls (stageComplex k B C s) q a))
  simp only [onH_cls]
  apply congrArg (cls (stageComplex k A C t) q)
  exact Subtype.ext (LinearMap.congr_fun (pre_natural k (A:=A) (B:=B) (C:=C) f q s t h) a.val)

theorem preFull_onH_eventual_bij31 (f : Chain A.cochain B.cochain) (q : ℤ)
    (hb : ∃ m : ℕ, ∀ t ≥ m, Function.Bijective
      (onH (preChain k (A:=A) (B:=B) (C:=C) f t) (q+1))) :
    Function.Bijective (onH (preFullChain k (A:=A) (B:=B) (C:=C) f) (q+1)) := by
  obtain ⟨m,hm⟩ := hb
  let F := onH (preFullChain k (A:=A) (B:=B) (C:=C) f) (q+1)
  constructor
  · intro x y hxy
    have hxy' : F (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨s,hs,z,hz⟩ := cofinalH31 k B C (q+1) m (x-y)
    let zs := onH (preChain k (A:=A) (B:=B) (C:=C) f s) (q+1) z
    have hz' : onH (ofStage k A C s) (q+1) zs = 0 := by
      change onH (ofStage k A C s) (q+1)
        (onH (preChain k (A:=A) (B:=B) (C:=C) f s) (q+1) z) = 0
      rw [← pre_onH_ofStage31, hz]
      exact hxy'
    obtain ⟨t,hst,ht⟩ := cofinalH_zero31 k A C q s zs hz'
    have hzt : onH (riseChain31 k B C hst) (q+1) z = 0 := by
      apply (hm t (hs.trans hst)).injective
      rw [pre_onH_rise31, map_zero]
      exact ht
    apply sub_eq_zero.mp
    rw [← hz, ← cofinalH_advance31 k B C (q+1) hst z, hzt, map_zero]
  · intro y
    obtain ⟨t,ht,z,hz⟩ := cofinalH31 k A C (q+1) m y
    obtain ⟨x,hx⟩ := (hm t ht).surjective z
    refine ⟨onH (ofStage k B C t) (q+1) x, ?_⟩
    rw [pre_onH_ofStage31, hx, hz]

#print axioms pre_onH_ofStage31
#print axioms pre_onH_rise31
#print axioms preFull_onH_eventual_bij31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
end
