import HigherReconstruction.HHDGLeftCohomology

/-!
# The left H⁰(Λ)-module structure on Hⁱ(Λ)

The presentation map π : Λ → R is assumed to present the degree-zero
cohomology, not to split multiplicatively. Arbitrary lifts give the
same operators on cycles modulo boundaries. This is a left module
over the possibly noncommutative R; there is no right finiteness input.
-/
namespace HigherReconstruction.HHSemi
open HHBarMap BarCoderivation BarDesuspension
noncomputable section
universe u
variable {k A R Λ : Type u} [Field k] [Ring R] [Algebra k R] [Ring Λ] [Algebra k Λ]
  {N : Model k A R} (P : DGSide N Λ)


theorem left_add (i : ℤ) (a b : P.weight 0) (x : Cohom P i) :
    leftCohom P i (a+b) x = leftCohom P i a x + leftCohom P i b x := by
  obtain ⟨z,rfl⟩ := cls_surjective P i x
  rw [left_apply,left_apply,left_apply,← map_add]
  exact congrArg (cls P i) (Subtype.ext (add_mul a.val b.val z.val))

theorem left_sub (i : ℤ) (a b : P.weight 0) (x : Cohom P i) :
    leftCohom P i (a-b) x = leftCohom P i a x - leftCohom P i b x := by
  obtain ⟨z,rfl⟩ := cls_surjective P i x
  rw [left_apply,left_apply,left_apply,← map_sub]
  exact congrArg (cls P i) (Subtype.ext (sub_mul a.val b.val z.val))

theorem left_mul (i : ℤ) (a b : P.weight 0) (x : Cohom P i) :
    leftCohom P i ⟨a.val*b.val,mul_weight_zero P a.property b.property⟩ x =
      leftCohom P i a (leftCohom P i b x) := by
  obtain ⟨z,rfl⟩ := cls_surjective P i x
  rw [left_apply,left_apply,left_apply]
  exact congrArg (cls P i) (Subtype.ext (mul_assoc a.val b.val z.val))

theorem left_one (i : ℤ) (x : Cohom P i) : leftCohom P i ⟨1,P.one_weight⟩ x = x := by
  obtain ⟨z,rfl⟩ := cls_surjective P i x
  rw [left_apply]
  exact congrArg (cls P i) (Subtype.ext (one_mul z.val))

theorem left_zero (i : ℤ) (x : Cohom P i) : leftCohom P i 0 x = 0 :=
  left_boundary P i 0 (P.weight (-1)).zero_mem (map_zero P.dQ) x

/-- Literal equality R = H⁰(Λ) in terms of the chosen strict quotient π. -/
structure Presents : Prop where
  surj : ∀ r : R, ∃ x : P.weight 0, P.π x.val = r
  ker : ∀ x : P.weight 0, P.π x.val = 0 → ∃ y ∈ P.weight (-1), P.dQ y = x.val

namespace Presents
variable {P} (q : Presents P)

def rep (r : R) : P.weight 0 := (q.surj r).choose
theorem π_rep (r : R) : P.π (q.rep r).val = r := (q.surj r).choose_spec

include q in
theorem congr (i : ℤ) {a b : P.weight 0} (h : P.π a.val = P.π b.val) (x : Cohom P i) :
    leftCohom P i a x = leftCohom P i b x := by
  apply sub_eq_zero.mp
  rw [← left_sub]
  obtain ⟨y,hy,e⟩ := q.ker (a-b) (by rw [Submodule.coe_sub,map_sub,h,sub_self])
  exact left_boundary P i (a-b) hy e x

abbrev Graded (_q : Presents P) (i : ℤ) := Cohom P i

instance leftModule (i : ℤ) : Module R (q.Graded i) where
  smul r x := leftCohom P i (q.rep r) x
  one_smul x := (q.congr i (a:=q.rep 1) (b:=⟨1,P.one_weight⟩)
    ((q.π_rep _).trans (map_one P.π).symm) x).trans (left_one P i x)
  mul_smul r s x := by
    let a : P.weight 0 := ⟨(q.rep r).val*(q.rep s).val,
      mul_weight_zero P (q.rep r).property (q.rep s).property⟩
    have h : P.π (q.rep (r*s)).val = P.π a.val := by
      change _ = P.π ((q.rep r).val*(q.rep s).val)
      rw [q.π_rep,map_mul,q.π_rep,q.π_rep]
    exact (q.congr i h x).trans (left_mul P i (q.rep r) (q.rep s) x)
  smul_add r x y := map_add (leftCohom P i (q.rep r)) x y
  smul_zero r := map_zero (leftCohom P i (q.rep r))
  add_smul r s x := by
    have h : P.π (q.rep (r+s)).val = P.π (q.rep r + q.rep s).val := by
      rw [q.π_rep,Submodule.coe_add,map_add,q.π_rep,q.π_rep]
    exact (q.congr i h x).trans (left_add P i (q.rep r) (q.rep s) x)
  zero_smul x := (q.congr i (a:=q.rep 0) (b:=0)
    ((q.π_rep _).trans (map_zero P.π).symm) x).trans (left_zero P i x)

theorem action (i : ℤ) (a : P.weight 0) (z : cycles P i) :
    letI := q.leftModule i
    P.π a.val • (cls P i z) = cls P i (leftCycle P i a z) :=
  (q.congr i (a:=q.rep _) (b:=a) (q.π_rep _) _).trans
    (left_apply P i a z)

instance tower (i : ℤ) : IsScalarTower k R (q.Graded i) := by
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  obtain ⟨z,rfl⟩ := cls_surjective P i x
  let u : P.weight 0 := ⟨c • (1:Λ), (P.weight 0).smul_mem _ P.one_weight⟩
  have h : P.π u.val = algebraMap k R c := by
    change P.π (c • (1:Λ)) = _
    rw [map_smul, map_one, Algebra.smul_def, mul_one]
  rw [← h, q.action, ← map_smul]
  apply congrArg (cls P i)
  apply Subtype.ext
  change (c • (1:Λ)) * z.val = _
  rw [smul_mul_assoc, one_mul]
  rfl

end Presents

end
end HigherReconstruction.HHSemi
