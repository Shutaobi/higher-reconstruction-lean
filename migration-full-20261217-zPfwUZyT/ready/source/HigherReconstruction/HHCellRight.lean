import HigherReconstruction.HHDGCoordinates

/-!
# The right H⁰-action on Hⁱ(Λ) at chain and quotient level

If a = d(y) has degree zero then z a = d((-1)^i z y) on cycles z of
degree i. This is different from the primitive used on the left.
-/
namespace HigherReconstruction.HHSemi
open HHBarMap BarCoderivation BarDesuspension BarMarked MulOpposite
noncomputable section
universe u
variable {k A R Λ : Type u} [Field k] [Ring R] [Algebra k R] [Ring Λ] [Algebra k Λ]
  {N : Model k A R} (P : DGSide N Λ)

theorem mul_zero_weight {x y : Λ} {i : ℤ} (hx : x ∈ P.weight i) (hy : y ∈ P.weight 0) :
    x*y ∈ P.weight i := by simpa only [add_zero] using P.mul_grade hx hy

theorem right_dQ {i : ℤ} {x : Λ} (hx : x ∈ P.weight i) {y : Λ} (hy : y ∈ P.weight 0) :
    P.dQ (x*y) = P.dQ x * y := by
  rw [P.dQ_leibniz hx,dQ_zero P hy,mul_zero,smul_zero,add_zero]

def rightCycle (i : ℤ) (u : P.weight 0) : cycles P i →ₗ[k] cycles P i where
  toFun z := ⟨z.val * u.val, by
    constructor
    · exact mul_zero_weight P z.property.1 u.property
    · change P.dQ _ = 0
      rw [right_dQ P z.property.1 u.property, LinearMap.mem_ker.mp z.property.2, zero_mul]⟩
  map_add' z z' := Subtype.ext (add_mul _ _ _)
  map_smul' c z := Subtype.ext (smul_mul_assoc _ _ _)

def rightCohom (i : ℤ) (u : P.weight 0) : Cohom P i →ₗ[k] Cohom P i :=
  (LinearMap.range (boundary P i)).mapQ (LinearMap.range (boundary P i)) (rightCycle P i u) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val*u.val,mul_zero_weight P x.property u.property⟩,
      Subtype.ext (right_dQ P x.property u.property)⟩)

theorem right_apply (i : ℤ) (u : P.weight 0) (z : cycles P i) :
    rightCohom P i u (cls P i z) = cls P i (rightCycle P i u z) := rfl

theorem right_boundary (i : ℤ) (u : P.weight 0)
    {y : Λ} (hy : y ∈ P.weight (-1)) (e : P.dQ y = u.val) (x : Cohom P i) :
    rightCohom P i u x = 0 := by
  obtain ⟨z,rfl⟩ := cls_surjective P i x
  rw [right_apply,cls_zero]
  refine ⟨koszulSign k i • (z.val*y),?_,?_⟩
  · rw [sub_eq_add_neg]
    exact Submodule.smul_mem _ _ (P.mul_grade z.property.1 hy)
  · rw [map_smul,P.dQ_leibniz z.property.1,e,LinearMap.mem_ker.mp z.property.2,zero_mul,
        zero_add,sign_smul_involutive]
    rfl

theorem right_add (i : ℤ) (a b : P.weight 0) (x : Cohom P i) :
    rightCohom P i (a+b) x = rightCohom P i a x + rightCohom P i b x := by
  obtain ⟨z,rfl⟩ := cls_surjective P i x
  rw [right_apply,right_apply,right_apply,← map_add]
  exact congrArg (cls P i) (Subtype.ext (mul_add z.val a.val b.val))

theorem right_sub (i : ℤ) (a b : P.weight 0) (x : Cohom P i) :
    rightCohom P i (a-b) x = rightCohom P i a x - rightCohom P i b x := by
  obtain ⟨z,rfl⟩ := cls_surjective P i x
  rw [right_apply,right_apply,right_apply,← map_sub]
  exact congrArg (cls P i) (Subtype.ext (mul_sub z.val a.val b.val))

theorem right_mul (i : ℤ) (a b : P.weight 0) (x : Cohom P i) :
    rightCohom P i ⟨a.val*b.val,mul_zero_weight P a.property b.property⟩ x =
      rightCohom P i b (rightCohom P i a x) := by
  obtain ⟨z,rfl⟩ := cls_surjective P i x
  rw [right_apply,right_apply,right_apply]
  exact congrArg (cls P i) (Subtype.ext (mul_assoc z.val a.val b.val).symm)

theorem right_one (i : ℤ) (x : Cohom P i) : rightCohom P i ⟨1,P.one_weight⟩ x = x := by
  obtain ⟨z,rfl⟩ := cls_surjective P i x
  rw [right_apply]
  exact congrArg (cls P i) (Subtype.ext (mul_one z.val))

theorem right_zero (i : ℤ) (x : Cohom P i) : rightCohom P i 0 x = 0 :=
  right_boundary P i 0 (P.weight (-1)).zero_mem (map_zero P.dQ) x

theorem commute (i : ℤ) (a b : P.weight 0) (x : Cohom P i) :
    leftCohom P i a (rightCohom P i b x) = rightCohom P i b (leftCohom P i a x) := by
  obtain ⟨z,rfl⟩ := cls_surjective P i x
  rw [right_apply,left_apply,left_apply,right_apply]
  exact congrArg (cls P i) (Subtype.ext (mul_assoc a.val z.val b.val).symm)

namespace Presents
variable {P} (q : Presents P)

include q in
theorem right_congr (i : ℤ) {a b : P.weight 0} (h : P.π a.val = P.π b.val) (x : Cohom P i) :
    rightCohom P i a x = rightCohom P i b x := by
  apply sub_eq_zero.mp
  rw [← right_sub]
  obtain ⟨y,hy,e⟩ := q.ker (a-b) (by rw [Submodule.coe_sub,map_sub,h,sub_self])
  exact right_boundary P i (a-b) hy e x

end Presents
end
end HigherReconstruction.HHSemi
