import HigherReconstruction.DiagonalBRTVCWOmegaCupOrdinaryStage31
import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalFullGenerators31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularPost31

/-! Actual ordinary maps act by the genuine cup on both full
singular Hom direct limits. Their Θ is precisely the existing
first-stage closed row, with no independent unit choice. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open DiagonalTower (Chain)
open BoundedSingularHom (Limit j thetaCycle)
open BoundedTheta (thetaChain)
open BoundedSingularPreStage (pre)
open BoundedSingularPre (preLimit pre_j)
open BoundedSingularPostStage (postLimit31 post_limit_j31 postStage31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupFull_postTheta31 (r : ℤ)
    (a : Limit k A B r) (f : Chain B.cochain C.cochain) :
    omegaFullDegree31 k A C (add_zero r) (boundedCupFull31 k r 0 a (thetaCycle k (A:=B) (B:=C) f).val) =
      postLimit31 k (A:=A) (B:=B) (C:=C) f r a := by
  obtain ⟨t,x,hx⟩ := Module.DirectLimit.exists_of a
  have h : j k A B r t x = a := hx
  rw [← h]
  change omegaFullDegree31 k A C (add_zero r)
    (boundedCupFull31 k r 0 (j k A B r t x) (j k B C 0 0 (thetaChain k (A:=B) (B:=C) f))) = _
  rw [boundedCupFull_j_j31,omegaFullDegree_j31,post_limit_j31]
  exact congrArg (j k A C r t) (boundedCupStage_postTheta31 k r t x f)

theorem boundedCupFull_preTheta31 (s : ℤ)
    (f : Chain A.cochain B.cochain) (b : Limit k B C s) :
    omegaFullDegree31 k A C (zero_add s) (boundedCupFull31 k 0 s (thetaCycle k (A:=A) (B:=B) f).val b) =
      preLimit k (A:=A) (B:=B) (C:=C) f s b := by
  obtain ⟨t,x,hx⟩ := Module.DirectLimit.exists_of b
  have h : j k B C s t x = b := hx
  rw [← h]
  change omegaFullDegree31 k A C (zero_add s)
    (boundedCupFull31 k 0 s (j k A B 0 0 (thetaChain k (A:=A) (B:=B) f)) (j k B C s t x)) = _
  rw [boundedCupFull_j_j31,omegaFullDegree_j31,pre_j]
  have hstage := congrArg (j k A C s t) (boundedCupStage_preTheta31 k s t f x)
  rw [cupColimit_j_rebase31] at hstage
  exact hstage

theorem boundedCupOrdinary_preId31 (A B : BoundedCoh R) (q : ℤ) (x : Limit k A B q) :
    preLimit k (A:=A) (B:=A) (C:=B) (Chain.id A.cochain) q x = x := by
  obtain ⟨t,y,hy⟩ := Module.DirectLimit.exists_of x
  have h : j k A B q t y = x := hy
  have hpre : pre k (A:=A) (B:=A) (C:=B) (Chain.id A.cochain) q t y = y := by
    funext n i
    change (y n i).comp (atStage k (M:=A.term i) (N:=A.term i) n LinearMap.id) = _
    rw [atStage_id,LinearMap.comp_id]
  rw [← h,pre_j,hpre]

theorem boundedCupOrdinary_postId31 (A B : BoundedCoh R) (q : ℤ) (x : Limit k A B q) :
    postLimit31 k (A:=A) (B:=B) (C:=B) (Chain.id B.cochain) q x = x := by
  obtain ⟨t,y,hy⟩ := Module.DirectLimit.exists_of x
  have h : j k A B q t y = x := hy
  have hpost : postStage31 k (A:=A) (B:=B) (C:=B) (Chain.id B.cochain) q t y = y := by
    funext n i
    let j₀ := BoundedSingularStage.idx q n t i
    change (atStage k (M:=B.term j₀) (N:=B.term j₀) t LinearMap.id).comp (y n i) = _
    rw [atStage_id,LinearMap.id_comp]
  rw [← h,post_limit_j31,hpost]

#print axioms boundedCupFull_postTheta31
#print axioms boundedCupFull_preTheta31
#print axioms boundedCupOrdinary_preId31
#print axioms boundedCupOrdinary_postId31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
