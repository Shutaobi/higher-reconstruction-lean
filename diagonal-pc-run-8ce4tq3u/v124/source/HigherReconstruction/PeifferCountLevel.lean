import HigherReconstruction.PeifferCountClasses
/-! # Quasi-isomorphism on the integer fibres of the unfolded labels -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect
open scoped Classical
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w}
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
open FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalScalar
open DiagonalTower DiagonalClasses DiagonalEnriched
open Characteristic.K Characteristic.K.Axis.Residual
open Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open Characteristic.Unfold
variable {I : Type w} [Fintype I] [di : DecidableEq I] {b : I → P k I} {e : Bool}
  {m : Ops k A} {g₀ : A → ℤ} {F : Rows k I A}
set_option synthInstance.maxHeartbeats 200000
variable {J : ℤ → Type} [∀ n, Fintype (J n)]
    {μ : Ops k (Sigma J)} {G : Rows k I (Sigma J)}
    (t : Taylor b e (susp J) μ G) (hm : Minimal (susp J) μ)

variable (q : ∀ n, Function.Bijective (t.onClasses hm n))
include q in
theorem level (s : ℤ) :
    LevelQuasi (susp J) (graded k I e) (terms t) (operations b e) s := by
  have ic : di = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst di
  have dec (x : Letters k (Sigma J)) (hx : x ∈ Fiber k (susp J) s) :
      ∃ a, send (s+1) a = x := send_onto (s+1) x (by rwa [add_sub_cancel_right])
  constructor
  · intro x hx
    obtain ⟨a,rfl⟩ := dec x hx
    rw [sent t hm]
    refine ⟨?_,?_⟩
    · have h := encode_mem (s+1) (cyclesOf t hm (s+1) a).val
      unfold target at h
      rwa [add_sub_cancel_right] at h
    · rw [← encode_d,show (model b e).c.d (s+1) (cyclesOf t hm (s+1) a).val = 0 from
        (cyclesOf t hm (s+1) a).property,map_zero]
  · intro x hx y hy h
    obtain ⟨a,rfl⟩ := dec x hx
    obtain ⟨z,rfl⟩ := encode_onto b e s hy
    rw [sent t hm,← encode_d] at h
    have ha : a = 0 := by
      apply (q (s+1)).1
      rw [map_zero,← cycles_cls]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change (cyclesOf t hm (s+1) a).val ∈ boundaries (model b e).c (s+1)
      exact (boundary_at _).mpr ⟨z,(encode_inj b e (s+1) h).symm⟩
    rw [ha,map_zero]
  · intro y hy h
    have mh : y ∈ target k I e (s+1) := by unfold target; rwa [add_sub_cancel_right]
    obtain ⟨z,rfl⟩ := encode_onto b e (s+1) mh
    have hz : (model b e).c.d (s+1) z = 0 := by
      apply encode_inj b e (s+1+1)
      rw [encode_d,h,map_zero]
    let v : cycles (model b e).c (s+1) := ⟨z,hz⟩
    obtain ⟨a,ha⟩ := (q (s+1)).2 (cls (model b e).c (s+1) v)
    rw [← cycles_cls] at ha
    obtain ⟨w,hw⟩ := (boundary_at _).mp ((cls_eq _ _).mp ha)
    change (model b e).c.d s w = (cyclesOf t hm (s+1) a).val - z at hw
    refine ⟨send (s+1) a,?_,encode b e s w,encode_mem s w,?_⟩
    · have h' := send_mem (s+1) a
      rwa [add_sub_cancel_right] at h'
    · rw [sent t hm,← encode_d,hw,map_sub]
      abel

#print axioms level

end HigherReconstruction.ContactDescent.Small.Bridge

