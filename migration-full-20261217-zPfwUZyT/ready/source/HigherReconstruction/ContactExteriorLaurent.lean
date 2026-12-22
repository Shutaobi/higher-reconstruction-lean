import HigherReconstruction.ContactExteriorTensor
import HigherReconstruction.ContactOddLaurentDiagonal

/-! Combine the genuine Laurent difference with all the explicit exterior
axis columns. This is augmented exact in every Laurent coordinate and
for every finite number of axes, without using a tensor-exactness axiom. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.ExteriorAxis

open HigherReconstruction.AbsoluteFixture HigherReconstruction.ContactFormal.OddLaurent
universe u
variable {k : Type u} [Field k]

def LaurentComplex (f : Laurent k →ₗ[k] Laurent k) : Complex k where
  V := Laurent k × Laurent k
  d := (0 : Laurent k × Laurent k →ₗ[k] Laurent k).prod
    (f ∘ₗ LinearMap.fst k _ _)
  square x := by
    change (0, f 0) = (0,0)
    simp

@[simp] theorem laurent_d (f : Laurent k →ₗ[k] Laurent k) (x : (LaurentComplex f).V) :
    (LaurentComplex f).d x = (0,f x.1) := rfl

def laurentAug (f : Laurent k →ₗ[k] Laurent k) (m : ℕ)
    (x : ((LaurentComplex f).tensorAxes m).V) : k :=
  atOne (((LaurentComplex f).collapse m).p x).2

theorem laurent_aug_boundary (f : Laurent k →ₗ[k] Laurent k)
    (fzero : ∀ z, atOne (f z) = 0) (m : ℕ) (x : ((LaurentComplex f).tensorAxes m).V) :
    laurentAug f m (((LaurentComplex f).tensorAxes m).d x) = 0 := by
  unfold laurentAug
  rw [((LaurentComplex f).collapse m).pd]
  exact fzero _

theorem laurent_aug_surjective (f : Laurent k →ₗ[k] Laurent k) (m : ℕ) :
    Function.Surjective (laurentAug f m) := by
  intro a
  refine ⟨((LaurentComplex f).collapse m).i (0,Finsupp.single 0 a),?_⟩
  unfold laurentAug
  rw [((LaurentComplex f).collapse m).pi]
  exact atOne_single 0 a

theorem laurent_lift_exact (f : Laurent k →ₗ[k] Laurent k)
    (injective : Function.Injective f)
    (exactness : ∀ v, atOne v = 0 ↔ ∃ u, f u = v)
    (m : ℕ) (x : ((LaurentComplex f).tensorAxes m).V) :
    ((LaurentComplex f).tensorAxes m).d x = 0 ∧ laurentAug f m x = 0
    ↔ ∃ y, ((LaurentComplex f).tensorAxes m).d y = x := by
  let D := LaurentComplex f
  let p := D.collapse m
  constructor
  · rintro ⟨closed,aug⟩
    have e : f (p.p x).1 = 0 := by
      have hp := p.pd x
      rw [closed,map_zero,laurent_d] at hp
      exact (congrArg Prod.snd hp).symm
    have e0 : (p.p x).1 = 0 := injective (e.trans (map_zero f).symm)
    obtain ⟨u,hu⟩ := (exactness (p.p x).2).mp aug
    have he : D.d (u,0) = p.p x := Prod.ext e0.symm hu
    refine ⟨p.h x + p.i (u,0),?_⟩
    rw [map_add,p.id,he]
    change (D.tensorAxes m).d x = 0 at closed
    simpa [closed] using p.retract x
  · rintro ⟨y,rfl⟩
    refine ⟨(D.tensorAxes m).square y, ?_⟩
    apply laurent_aug_boundary
    intro z
    exact (exactness (f z)).2 ⟨z,rfl⟩

theorem ordinary_diagonal_exact (m : ℕ)
    (x : ((LaurentComplex (diffS (k:=k))).tensorAxes m).V) :
    ((LaurentComplex diffS).tensorAxes m).d x = 0 ∧ laurentAug diffS m x = 0
    ↔ ∃ y, ((LaurentComplex diffS).tensorAxes m).d y = x :=
  laurent_lift_exact diffS diffS_injective diffS_exact m x

theorem odd_diagonal_exact (n : ℤ) (m : ℕ)
    (x : ((LaurentComplex (rightDifference (k:=k) n)).tensorAxes m).V) :
    ((LaurentComplex (rightDifference n)).tensorAxes m).d x = 0
    ∧ laurentAug (rightDifference n) m x = 0
    ↔ ∃ y, ((LaurentComplex (rightDifference n)).tensorAxes m).d y = x :=
  laurent_lift_exact (rightDifference n) (rightDifference_injective n) (rightDifference_exact n) m x

#print axioms laurent_lift_exact
#print axioms ordinary_diagonal_exact
#print axioms odd_diagonal_exact
end HigherReconstruction.ContactFormal.ExteriorAxis
