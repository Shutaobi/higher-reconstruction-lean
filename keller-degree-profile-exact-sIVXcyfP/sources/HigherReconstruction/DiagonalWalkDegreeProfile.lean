import HigherReconstruction.DiagonalWalkCoeffs
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! # Homogeneous profiles and actual walk slots

A profile remembers the endpoints, every intermediate object, and the
integer degree of every factor. Evaluation produces the literal walk
with this object and degree string, including the empty word. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {x y z : S} {n : ℕ}

set_option maxHeartbeats 550000

inductive DegreeProfile (S : Type w) (x : S) : S → ℕ → Type w
  | nil : DegreeProfile S x x 0
  | cons {y z : S} {n : ℕ} (p : ℤ) (t : DegreeProfile S x y n) :
      DegreeProfile S x z (n+1)

namespace DegreeProfile

def weight : ∀ {x y : S} {n : ℕ}, DegreeProfile S x y n → ℤ
  | _, _, _, .nil => 0
  | _, _, _, .cons p t => p-1+weight t

def factor (L : Table.{u,v,w} k S) :
    ∀ {x y : S} {n : ℕ}, DegreeProfile S x y n → Fin n → ModuleCat.{v} k
  | _, _, _, .nil, i => Fin.elim0 i
  | _, _, _, @DegreeProfile.cons _ _ y z _ p t, i =>
      Fin.cases (ModuleCat.of k ((Table.hom L y z).X p)) (factor L t) i

abbrev Input (L : Table.{u,v,w} k S) (s : DegreeProfile S x y n) :=
  ∀ i : Fin n, (factor L s i : Type v)

def eval (L : Table.{u,v,w} k S) :
    ∀ {x y : S} {n : ℕ} (s : DegreeProfile S x y n), Input L s → Walk L x y
  | x, _, _, .nil, _ => .nil x
  | _, _, _, .cons p t, a => .cons (p:=p) (a 0) (eval L t (Fin.tail a))

variable (L : Table.{u,v,w} k S)

theorem eval_cons (p : ℤ) (s : DegreeProfile S x y n)
    (a₀ : (Table.hom L y z).X p) (a : Input L s) :
    eval L (.cons (z:=z) p s)
      (Fin.cons (α:=fun i => (factor L (.cons (z:=z) p s) i : Type v)) a₀ a) =
      .cons a₀ (eval L s a) := by
  simp only [eval, Fin.cons_zero, Fin.tail_cons]

theorem eval_weight (s : DegreeProfile S x y n) :
    ∀ a : Input L s, (eval L s a).deg = weight s := by
  induction s with
  | nil => intro _; rfl
  | cons p s ih =>
    intro a
    change p-1+(eval L s (Fin.tail a)).deg = p-1+weight s
    rw [ih]

/-- Every actual homogeneous word, including each unit input and each
empty word, is the evaluation of its homogeneous profile. -/
theorem covers (v₀ : Walk L x y) :
    ∃ (n : ℕ) (s : DegreeProfile S x y n) (a : Input L s), eval L s a = v₀ := by
  induction v₀ with
  | nil => exact ⟨0, .nil, fun i => Fin.elim0 i, rfl⟩
  | @cons y z p f t ih =>
    obtain ⟨n,s,a,ha⟩ := ih
    let c : DegreeProfile S x z (n+1) := .cons p s
    refine ⟨n+1,c,Fin.cons (α:=fun i => (factor L c i : Type v)) f a,?_⟩
    exact (eval_cons L p s f a).trans (congrArg (Walk.cons f) ha)

/-- Varying any coordinate of the tensor input is exactly varying an
actual Walk slot, with fixed prefix and suffix in multiplication order. -/
theorem update_is_slot (s : DegreeProfile S x y n) :
    ∀ (a : Input L s) (i : Fin n),
    ∃ (b c : S) (p : ℤ) (v₀ : Walk L c y) (u₀ : Walk L x b)
      (e : (factor L s i : Type v) ≃ₗ[k] (Table.hom L b c).X p),
      ∀ m, eval L s (Function.update a i m) = v₀.append (.cons (e m) u₀) := by
  induction s with
  | nil =>
    intro _ i
    exact Fin.elim0 i
  | @cons y z n p s ih =>
    intro a
    refine Fin.consCases (fun head tail i => ?_) a
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨y,z,p,.nil z,eval L s tail,LinearEquiv.refl k _,?_⟩
      intro m
      simp only [Fin.update_cons_zero, eval_cons, Walk.append_nil, LinearEquiv.refl_apply]
    · obtain ⟨b,c,q,v₀,u₀,e,he⟩ := ih tail j
      refine ⟨b,c,q,.cons head v₀,u₀,e,?_⟩
      intro m
      rw [← Fin.cons_update,eval_cons,he,Walk.append_cons]

#print axioms eval_cons
#print axioms eval_weight
#print axioms covers
#print axioms update_is_slot
end DegreeProfile
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
